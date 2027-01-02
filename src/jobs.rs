//! How many programs to run at once: one per core, and fewer when there is not enough
//! free memory for that. `LEANLIFT_JOBS` sets the number by hand.

use std::fs::read_to_string;
use std::path::Path;
use std::process::Command;

/// What one run may take while errors are planted, in MB: a compiler, or a small Lean file.
pub const SMALL: u64 = 500;

/// How many programs of `each` MB to start together. Never 0.
pub fn at_once(each: u64) -> usize {
    if let Some(n) = std::env::var("LEANLIFT_JOBS").ok().and_then(|s| s.trim().parse().ok()).filter(|n| *n > 0) {
        return n;
    }
    fit(std::thread::available_parallelism().map_or(2, |n| n.get()), free_mb(), each)
}

/// A tenth stays free. Where the free memory can't be read, at most three.
fn fit(cores: usize, free: Option<u64>, each: u64) -> usize {
    let most = free.map_or(3, |f| (f - f / 10) / each.max(1));
    cores.min(usize::try_from(most).unwrap_or(usize::MAX)).max(1)
}

/// Is there room for one more now? Other programs may have taken memory since the start.
pub fn room(each: u64) -> bool {
    std::env::var_os("LEANLIFT_JOBS").is_some() || free_mb().is_none_or(|f| f >= each)
}

/// Free memory in MB: what the machine has left, or what this container may still take
/// when that is less.
fn free_mb() -> Option<u64> {
    if cfg!(target_os = "macos") {
        let out = Command::new("vm_stat").output().ok()?;
        return vm_stat(&String::from_utf8_lossy(&out.stdout));
    }
    let machine = meminfo(&read_to_string("/proc/meminfo").ok()?)?;
    let groups = read_to_string("/proc/self/cgroup").unwrap_or_default();
    Some(container(&groups, Path::new("/sys/fs/cgroup")).map_or(machine, |c| c.min(machine)))
}

fn meminfo(s: &str) -> Option<u64> {
    let kb: u64 = s.lines().find_map(|l| l.strip_prefix("MemAvailable:"))?.trim().strip_suffix("kB")?.trim().parse().ok()?;
    Some(kb / 1024)
}

/// The least that is left in our memory groups and the ones around them. Both versions of
/// cgroup; `groups` is /proc/self/cgroup.
fn container(groups: &str, root: &Path) -> Option<u64> {
    let mut least: Option<u64> = None;
    for l in groups.lines() {
        let mut f = l.splitn(3, ':').skip(1);
        let (Some(kind), Some(path)) = (f.next(), f.next()) else { continue };
        let (top, max, used, file) = if kind.is_empty() {
            (root.to_path_buf(), "memory.max", "memory.current", ["inactive_file ", "active_file "])
        } else if kind.split(',').any(|k| k == "memory") {
            (root.join("memory"), "memory.limit_in_bytes", "memory.usage_in_bytes", ["total_inactive_file ", "total_active_file "])
        } else { continue };
        // Inside a container the path may be the host's, so the top is tried in any case.
        let own = top.join(path.trim_start_matches('/'));
        for d in own.ancestors().take_while(|d| d.starts_with(&top)) {
            let num = |n: &str| read_to_string(d.join(n)).ok()?.trim().parse::<u64>().ok();
            let (Some(max), Some(used)) = (num(max), num(used)) else { continue };
            // Files kept in memory count as used, and are dropped when memory is short.
            let stat = read_to_string(d.join("memory.stat")).unwrap_or_default();
            let kept: u64 = stat.lines().filter_map(|l| file.iter().find_map(|f| l.strip_prefix(f))?.trim().parse::<u64>().ok()).sum();
            let left = max.saturating_sub(used.saturating_sub(kept)) >> 20;
            least = Some(least.map_or(left, |x| x.min(left)));
        }
    }
    least
}

/// macOS: pages that are free, or can be taken back without writing them out.
fn vm_stat(s: &str) -> Option<u64> {
    let page: u64 = s.split("page size of ").nth(1)?.split(' ').next()?.parse().ok()?;
    let n = |name: &str| s.lines().find_map(|l| l.strip_prefix(name)?.trim().trim_end_matches('.').parse::<u64>().ok());
    let pages = n("Pages free:")? + ["Pages inactive:", "Pages speculative:", "Pages purgeable:"].iter().filter_map(|p| n(p)).sum::<u64>();
    Some((pages * page) >> 20)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fewer_when_memory_is_short() {
        assert_eq!(fit(4, Some(64_000), 2200), 4); // the cores decide
        assert_eq!(fit(16, Some(15_000), 2200), 6); // the memory does
        assert_eq!(fit(4, Some(5_000), 2200), 2);
        assert_eq!(fit(4, Some(300), 2200), 1); // never none
        assert_eq!((fit(8, None, 2200), fit(2, None, 2200)), (3, 2));
    }

    #[test]
    fn what_linux_says() {
        assert_eq!(meminfo("MemTotal:  16473088 kB\nMemFree: 1 kB\nMemAvailable:    8388608 kB\n"), Some(8192));
        assert_eq!(meminfo("MemTotal: 1 kB\n"), None);
    }

    #[test]
    fn what_macos_says() {
        let s = "Mach Virtual Memory Statistics: (page size of 16384 bytes)\nPages free:                               65536.\n\
                 Pages active:                            900000.\nPages inactive:                          131072.\n\
                 Pages speculative:                        65536.\nPages purgeable:                              0.\n";
        assert_eq!(vm_stat(s), Some(4096));
        assert_eq!(vm_stat("nothing"), None);
    }

    #[test]
    fn the_smallest_container_decides() {
        let root = std::env::temp_dir().join(format!("leanlift-jobs-{}", std::process::id()));
        let group = |d: &str, files: &[(&str, &str)]| {
            std::fs::create_dir_all(root.join(d)).unwrap();
            for (n, v) in files { std::fs::write(root.join(d).join(n), v).unwrap(); }
        };
        const G: u64 = 1 << 30;
        let b = |n: u64| (n * G).to_string();
        // Version 2: 8 GB allowed, 5 used, 2 of them files. The group around it sets no limit.
        group("a", &[("memory.max", "max\n"), ("memory.current", &b(6))]);
        group("a/b", &[("memory.max", &b(8)), ("memory.current", &b(5)), ("memory.stat", &format!("anon 1\ninactive_file {G}\nactive_file {G}\n"))]);
        assert_eq!(container("0::/a/b\n", &root), Some(5 * 1024));
        // Version 1, where the outer group has less left than the inner one.
        group("memory/x", &[("memory.limit_in_bytes", &b(4)), ("memory.usage_in_bytes", &b(3))]);
        group("memory/x/y", &[("memory.limit_in_bytes", &b(4)), ("memory.usage_in_bytes", &b(1))]);
        assert_eq!(container("5:cpu:/\n4:memory:/x/y\n0::/none\n", &root), Some(1024));
        assert_eq!(container("0::/none\n", &root), None);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
