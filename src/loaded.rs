//! A program that loads a context once and then answers one request after another: the
//! two that `lift propose` keeps beside a goal (`ProofGate parser`, `lean/Rehearse.lean`).
//! A request is a line `<number> <file>`. The answer is what comes before the line
//! `DONE <number>…`, so a stray line can't be taken for the answer to a later request.

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

pub struct Loaded {
    child: Child,
    stdin: ChildStdin,
    lines: Receiver<String>,
    asked: usize,
}

pub enum Said {
    /// The lines before `DONE`, and what follows the number on that line.
    Done(String, String),
    TimedOut,
    /// It ended, or could not be asked.
    Gone,
}

impl Loaded {
    /// `c` has its folder and environment already.
    pub fn start(mut c: Command) -> Option<Loaded> {
        use std::os::unix::process::CommandExt;
        let mut child = c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).process_group(0).spawn().ok()?;
        let (stdin, stdout) = (child.stdin.take()?, child.stdout.take()?);
        let (to, lines) = channel();
        std::thread::spawn(move || {
            for l in BufReader::new(stdout).split(b'\n').map_while(Result::ok) {
                if to.send(String::from_utf8_lossy(&l).into_owned()).is_err() { break; }
            }
        });
        Some(Loaded { child, stdin, lines, asked: 0 })
    }

    /// After anything but `Done`, start another one.
    pub fn ask(&mut self, file: &str, limit: Duration) -> Said {
        self.asked += 1;
        if file.contains('\n') || writeln!(self.stdin, "{} {file}", self.asked).is_err() { return Said::Gone; }
        let (end, done) = (Instant::now() + limit, format!("DONE {}", self.asked));
        let mut text = String::new();
        loop {
            match self.lines.recv_timeout(end.saturating_duration_since(Instant::now())) {
                Ok(l) => match l.strip_prefix(&done) {
                    Some(rest) if rest.is_empty() || rest.starts_with(' ') => return Said::Done(text, rest.trim().into()),
                    _ => { text += &l; text.push('\n'); }
                },
                Err(RecvTimeoutError::Timeout) => return Said::TimedOut,
                Err(RecvTimeoutError::Disconnected) => return Said::Gone,
            }
        }
    }
}

impl Drop for Loaded {
    fn drop(&mut self) {
        let _ = Command::new("kill").args(["-KILL", "--", &format!("-{}", self.child.id())]).stderr(Stdio::null()).status();
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sh(script: &str) -> Loaded {
        let mut c = Command::new("sh");
        c.args(["-c", script]);
        Loaded::start(c).unwrap()
    }
    const S: Duration = Duration::from_secs(5);

    #[test]
    fn answers_belong_to_their_request() {
        // Prints a line that looks like the end of the next answer.
        let mut l = sh(r#"while read n f; do echo "GATE reject $f"; echo "DONE $((n+1))"; echo "DONE $n ok"; done"#);
        for f in ["a b", "c"] {
            let Said::Done(text, rest) = l.ask(f, S) else { panic!() };
            assert!(text.starts_with(&format!("GATE reject {f}\n")) && rest == "ok", "{text:?} {rest:?}");
        }
    }

    #[test]
    fn no_answer_is_not_an_answer() {
        assert!(matches!(sh("sleep 60").ask("a", Duration::from_millis(50)), Said::TimedOut));
        assert!(matches!(sh("exit 0").ask("a", S), Said::Gone));
        assert!(matches!(sh("read l; echo GATE ok; echo DONE 12").ask("a", S), Said::Gone));
    }
}
