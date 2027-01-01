//! Built-in example registry. Each entry wires a source kernel to a *front-end*
//! (how its candidate Lean is obtained), a source language (oracle strategy), a
//! signature, a semantic profile, and a vector generator.

use crate::compare::Profile;
use crate::frontend::Frontend;
use crate::lang::Lang;
use crate::sig::{FloatType, IntType, Signature, Ty};
use crate::vectors::{self, Vector};
use std::path::PathBuf;

pub struct Example {
    pub name: &'static str,
    pub lang: Lang,
    pub source: PathBuf, // the native/EVM oracle (ground truth)
    pub fn_name: &'static str,
    pub signature: Signature,
    pub profile: Profile,
    pub gen: fn() -> Vec<Vector>,
    pub frontend: Frontend, // how the candidate Lean is produced
    pub proof_frag: Option<PathBuf>, // L3 theorem fragment (Aeneas examples)
}

pub const NAMES: &[&str] = &[
    "streamed", "avg", "rust-streamed", "cpp-streamed", "cpp-dot2", "go-avg", "sol-dot2",
    "rust-isqrt", "cpp-isqrt", "rust-bisect", "cpp-bisect", "quant", "cpp-quant", "models-fire",
    // cpp2rust path: C++ → Rust (external cpp2rust tool) → Charon+Aeneas → Lean.
    // Deterministic, no LLM; self-skips when cpp2rust is not built.
    "c2r-avg", "c2r-isqrt", "c2r-dot2",
    "link-buffer", "rta-kernel",
    // PLAN-concurrency E1: the SC-only order-book / sweep cores in safe Rust.
    "orderbook-bid", "orderbook-ask", "sweep-fill",
    // float path (Phase 1 smoke + the optimization ladder)
    "fadd", "cpp-fadd",
    "opt-gss", "cpp-opt-gss",
    "opt-gd", "cpp-opt-gd",
    "opt-hj", "cpp-opt-hj",
    // float32 path (real binary32 vs binary64 differences)
    "fadd32", "cpp-fadd32",
    // f32 reordered-reduction validation (exercises --float-tol ulp/rel)
    "fdot4",
    // QLSS/QSVT inversion-polynomial kernel: Clenshaw Chebyshev eval (LE1-a)
    "cheb-eval", "cpp-cheb-eval",
];

fn lean_lib() -> PathBuf {
    PathBuf::from("lean")
}


fn u(width: IntType, n: usize) -> Signature {
    Signature { args: vec![Ty::Int(width); n], ret: Ty::Int(width) }
}

/// An all-`f64` signature of arity `n` (the float-kernel shape `f(x…) -> y`).
fn f64s(n: usize) -> Signature {
    Signature { args: vec![Ty::Float(FloatType::F64); n], ret: Ty::Float(FloatType::F64) }
}

/// An all-`f32` signature of arity `n`.
fn f32s(n: usize) -> Signature {
    Signature { args: vec![Ty::Float(FloatType::F32); n], ret: Ty::Float(FloatType::F32) }
}

/// A C++ version of a Rust example that must give the same answers as the Rust.
pub fn cpp_mirror(name: &str) -> Option<PathBuf> {
    match name {
        "rust-streamed" => Some("examples/streamed/streamed.cpp".into()),
        "rust-isqrt" => Some("examples/isqrt/isqrt.cpp".into()),
        "rust-bisect" => Some("examples/bisect/bisect.cpp".into()),
        _ => None,
    }
}

pub fn lookup(name: &str) -> Option<Example> {
    match name {
        "streamed" => Some(Example {
            name: "streamed",
            lang: Lang::Cpp,
            source: "examples/streamed/streamed.cpp".into(),
            fn_name: "streamed",
            signature: u(IntType::U64, 4),
            profile: Profile::Streamed,
            gen: vectors::streamed_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/streamed/Streamed.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "avg" => Some(Example {
            name: "avg",
            lang: Lang::Cpp,
            source: "examples/avg/avg.cpp".into(),
            fn_name: "avg",
            signature: u(IntType::U32, 2),
            profile: Profile::Avg,
            gen: vectors::avg_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/avg/Avg.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        // Sound path: candidate Lean EXTRACTED from Rust by Charon+Aeneas,
        // validated against that same Rust, compiled and run. The C++ version is
        // a second reference (`cpp_mirror`).
        "rust-streamed" => Some(Example {
            name: "rust-streamed",
            lang: Lang::Rust,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "streamed",
            signature: u(IntType::U64, 4),
            profile: Profile::Streamed,
            gen: vectors::streamed_vectors,
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "streamed".into(),
            },
            proof_frag: Some("examples/streamed/StreamedProofs.lean".into()),
        }),
        // LLM path, C++.
        "cpp-streamed" => Some(Example {
            name: "cpp-streamed",
            lang: Lang::Cpp,
            source: "examples/streamed/streamed.cpp".into(),
            fn_name: "streamed",
            signature: u(IntType::U64, 4),
            profile: Profile::Streamed,
            gen: vectors::streamed_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        "cpp-dot2" => Some(Example {
            name: "cpp-dot2",
            lang: Lang::Cpp,
            source: "examples/dot2/dot2.cpp".into(),
            fn_name: "dot2",
            signature: u(IntType::U32, 4),
            profile: Profile::Dot2,
            gen: vectors::dot2_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // LLM path, Go — avg again, but Go also wraps on overflow.
        "go-avg" => Some(Example {
            name: "go-avg",
            lang: Lang::Go,
            source: "examples/go/avg.go".into(),
            fn_name: "avg",
            signature: u(IntType::U32, 2),
            profile: Profile::Avg,
            gen: vectors::avg_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // LLM path, Solidity — dot2 in an `unchecked` block (so it wraps).
        "sol-dot2" => Some(Example {
            name: "sol-dot2",
            lang: Lang::Solidity,
            source: "examples/solidity/Dot2.sol".into(),
            fn_name: "dot2",
            signature: u(IntType::U32, 4),
            profile: Profile::Dot2,
            gen: vectors::dot2_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // First numerical kernel (a LOOP): integer square root over u32.
        "rust-isqrt" => Some(Example {
            name: "rust-isqrt",
            lang: Lang::Rust,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "isqrt",
            signature: u(IntType::U32, 1),
            profile: Profile::Isqrt,
            gen: vectors::isqrt_vectors,
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "isqrt".into(),
            },
            proof_frag: Some("examples/isqrt/IsqrtProofs.lean".into()),
        }),
        "cpp-isqrt" => Some(Example {
            name: "cpp-isqrt",
            lang: Lang::Cpp,
            source: "examples/isqrt/isqrt.cpp".into(),
            fn_name: "isqrt",
            signature: u(IntType::U32, 1),
            profile: Profile::Isqrt,
            gen: vectors::isqrt_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // First numerical METHOD: bisection with ε-termination.
        "rust-bisect" => Some(Example {
            name: "rust-bisect",
            lang: Lang::Rust,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "bisect_sqrt",
            signature: u(IntType::U32, 2),
            profile: Profile::Bisect,
            gen: vectors::bisect_vectors,
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "bisect_sqrt".into(),
            },
            proof_frag: Some("examples/bisect/BisectProofs.lean".into()),
        }),
        "cpp-bisect" => Some(Example {
            name: "cpp-bisect",
            lang: Lang::Cpp,
            source: "examples/bisect/bisect.cpp".into(),
            fn_name: "bisect_sqrt",
            signature: u(IntType::U32, 2),
            profile: Profile::Bisect,
            gen: vectors::bisect_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // cpp2rust path: the C++ source is machine-translated to Rust by the
        // external cpp2rust tool, then the generated crate goes through the
        // sound Rust path (Charon+Aeneas). The translation is untrusted; the
        // differential oracle (original C++ binary vs extracted Lean) disposes.
        "c2r-avg" => Some(Example {
            name: "c2r-avg",
            lang: Lang::Cpp,
            source: "examples/avg/avg.cpp".into(),
            fn_name: "avg",
            signature: u(IntType::U32, 2),
            profile: Profile::Avg,
            gen: vectors::avg_vectors,
            frontend: Frontend::Cpp2Rust {
                source: "examples/avg/avg.cpp".into(),
                entrypoint: "avg".into(),
            },
            proof_frag: None,
        }),
        "c2r-isqrt" => Some(Example {
            name: "c2r-isqrt",
            lang: Lang::Cpp,
            source: "examples/isqrt/isqrt.cpp".into(),
            fn_name: "isqrt",
            signature: u(IntType::U32, 1),
            profile: Profile::Isqrt,
            gen: vectors::isqrt_vectors,
            frontend: Frontend::Cpp2Rust {
                source: "examples/isqrt/isqrt.cpp".into(),
                entrypoint: "isqrt".into(),
            },
            // Same postcondition as rust-isqrt, proved over the extraction of
            // the MACHINE-TRANSLATED Rust (wrapping ops instead of checked).
            proof_frag: Some("examples/isqrt/C2rIsqrtProofs.lean".into()),
        }),
        "c2r-dot2" => Some(Example {
            name: "c2r-dot2",
            lang: Lang::Cpp,
            source: "examples/dot2/dot2.cpp".into(),
            fn_name: "dot2",
            signature: u(IntType::U32, 4),
            profile: Profile::Dot2,
            gen: vectors::dot2_vectors,
            frontend: Frontend::Cpp2Rust {
                source: "examples/dot2/dot2.cpp".into(),
                entrypoint: "dot2".into(),
            },
            proof_frag: None,
        }),
        // Parametric float-cast rounding: ONE quantizer across fp8 → f64 (the
        // format is the `prec` arg). Hand-written Lean model vs the C++ oracle;
        // the rounding-error bound |q-n| ≤ ulp/2 is checked empirically (L1).
        "quant" => Some(Example {
            name: "quant",
            lang: Lang::Cpp,
            source: "examples/quant/quant.cpp".into(),
            fn_name: "quantize_rne",
            signature: Signature {
                args: vec![Ty::Int(IntType::U8), Ty::Int(IntType::U64)],
                ret: Ty::Int(IntType::U64),
            },
            profile: Profile::Quant,
            gen: vectors::quant_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/quant/Quant.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-quant" => Some(Example {
            name: "cpp-quant",
            lang: Lang::Cpp,
            source: "examples/quant/quant.cpp".into(),
            fn_name: "quantize_rne",
            signature: Signature {
                args: vec![Ty::Int(IntType::U8), Ty::Int(IntType::U64)],
                ret: Ty::Int(IntType::U64),
            },
            profile: Profile::Quant,
            gen: vectors::quant_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // The Aeneas DOGFOOD (PLAN-verification §V3): leanlift extracts its OWN
        // Petri firing kernel (`fire_place = m - pre + post`, the scalar body of
        // `src/models/ir.rs::fire_marking`) from Rust via Charon+Aeneas and proves
        // it sorry-free against the concrete u32 instances of `Petri.lean`'s
        // `fire_le` / `le_preserved`. Prove-only: the verify/oracle fields are
        // unused by `lift prove`. `lift prove models-fire`.
        // PLAN-concurrency E1: the order-book bitmap scans and the sweep's fill
        // step, in safe Rust, extracted by Charon+Aeneas and proved (L3).
        // Prove-only: the verify/oracle fields are unused by `lift prove`.
        "orderbook-bid" => Some(Example {
            name: "orderbook-bid",
            lang: Lang::Cpp,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "best_bid",
            signature: u(IntType::U64, 1),
            profile: Profile::Avg, // unused by prove
            gen: vectors::avg_vectors, // unused by prove
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "best_bid".into(),
            },
            proof_frag: Some("examples/orderbook/BestBidProofs.lean".into()),
        }),
        "orderbook-ask" => Some(Example {
            name: "orderbook-ask",
            lang: Lang::Cpp,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "best_ask",
            signature: u(IntType::U64, 1),
            profile: Profile::Avg, // unused by prove
            gen: vectors::avg_vectors, // unused by prove
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "best_ask".into(),
            },
            proof_frag: Some("examples/orderbook/BestAskProofs.lean".into()),
        }),
        "sweep-fill" => Some(Example {
            name: "sweep-fill",
            lang: Lang::Cpp,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "fill_take",
            signature: u(IntType::U32, 3),
            profile: Profile::Avg, // unused by prove
            gen: vectors::avg_vectors, // unused by prove
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "fill_take".into(),
            },
            proof_frag: Some("examples/orderbook/FillTakeProofs.lean".into()),
        }),
        "models-fire" => Some(Example {
            name: "models-fire",
            lang: Lang::Cpp,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "fire_place",
            signature: u(IntType::U32, 3),
            profile: Profile::Avg, // unused by prove (no differential oracle)
            gen: vectors::avg_vectors, // unused by prove
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "fire_place".into(),
            },
            proof_frag: Some("examples/models/FireProofs.lean".into()),
        }),
        // The code→Lean leg of the perf-demo (PLAN-perf-demo): the link sender's
        // buffer `admit` arithmetic, extracted from Rust by Charon+Aeneas and
        // proved sorry-free to keep `buf ≤ K` (no overflow) — the CODE twin of the
        // model→Lean bound `lift model prove link`. `lift prove link-buffer`.
        "link-buffer" => Some(Example {
            name: "link-buffer",
            lang: Lang::Cpp,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "admit",
            signature: u(IntType::U32, 2),
            profile: Profile::Avg, // unused by prove
            gen: vectors::avg_vectors, // unused by prove
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "admit".into(),
            },
            proof_frag: Some("examples/models/BufferProofs.lean".into()),
        }),
        // The DEDUCTIVE companion to the R2 Kani RTA proof (PLAN-qnet-rta §A):
        // the RTA interference term `⌈r/tj⌉·cj`, extracted from Rust by
        // Charon+Aeneas and proved to equal its spec sorry-free — leanlift
        // certifying its own schedulability kernel. `lift prove rta-kernel`.
        "rta-kernel" => Some(Example {
            name: "rta-kernel",
            lang: Lang::Cpp,
            source: "examples/rust-kernels/src/lib.rs".into(),
            fn_name: "rta_term",
            signature: u(IntType::U32, 3),
            profile: Profile::Avg, // unused by prove
            gen: vectors::avg_vectors, // unused by prove
            frontend: Frontend::RustAeneas {
                crate_dir: "examples/rust-kernels".into(),
                entrypoint: "rta_term".into(),
            },
            proof_frag: Some("examples/models/RtaProofs.lean".into()),
        }),
        // ── Float path ──────────────────────────────────────────────────────
        // Phase-1 smoke: f64 addition, hand candidate vs the C++ `double` oracle.
        "fadd" => Some(Example {
            name: "fadd",
            lang: Lang::Cpp,
            source: "examples/fadd/fadd.cpp".into(),
            fn_name: "fadd",
            signature: f64s(2),
            profile: Profile::Fadd,
            gen: vectors::fadd_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/fadd/Fadd.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-fadd" => Some(Example {
            name: "cpp-fadd",
            lang: Lang::Cpp,
            source: "examples/fadd/fadd.cpp".into(),
            fn_name: "fadd",
            signature: f64s(2),
            profile: Profile::Fadd,
            gen: vectors::fadd_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // float32 smoke: binary32 addition (Lean Float32 ≡ C++ float).
        "fadd32" => Some(Example {
            name: "fadd32",
            lang: Lang::Cpp,
            source: "examples/fadd/fadd32.cpp".into(),
            fn_name: "fadd32",
            signature: f32s(2),
            profile: Profile::Fadd,
            gen: vectors::fadd32_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/fadd/Fadd32.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-fadd32" => Some(Example {
            name: "cpp-fadd32",
            lang: Lang::Cpp,
            source: "examples/fadd/fadd32.cpp".into(),
            fn_name: "fadd32",
            signature: f32s(2),
            profile: Profile::Fadd,
            gen: vectors::fadd32_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // f32 4-term dot product: the model sums the four products PAIRWISE while
        // the C++ oracle sums them left-to-right. Reassociation ⇒ not bit-exact, so
        // it conforms only under `--float-tol` — the canonical reordered-reduction
        // validation. Run: `lift verify fdot4 --float-tol rel:1e-6`.
        "fdot4" => Some(Example {
            name: "fdot4",
            lang: Lang::Cpp,
            source: "examples/fdot/fdot4.cpp".into(),
            fn_name: "fdot4",
            signature: f32s(8),
            profile: Profile::Fdot4,
            gen: vectors::fdot4_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/fdot/Fdot4.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        // Degree-3 Chebyshev series via Clenshaw — the fixed-arity reformulation
        // of `quantum-core::linalg::chebyshev::eval_chebyshev` (the QSVT/QLSS
        // inversion polynomial). f64, only + - *, so bit-exact: Lean binary64 ≡
        // C++ `double`. LEAN_ERROR_PLAN LE1-a. `lift verify cheb-eval`.
        "cheb-eval" => Some(Example {
            name: "cheb-eval",
            lang: Lang::Cpp,
            source: "examples/cheb/cheb_eval.cpp".into(),
            fn_name: "cheb_eval4",
            signature: f64s(5),
            profile: Profile::ChebEval,
            gen: vectors::cheb_eval_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/cheb/ChebEval.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-cheb-eval" => Some(Example {
            name: "cpp-cheb-eval",
            lang: Lang::Cpp,
            source: "examples/cheb/cheb_eval.cpp".into(),
            fn_name: "cheb_eval4",
            signature: f64s(5),
            profile: Profile::ChebEval,
            gen: vectors::cheb_eval_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // 1D optimization: golden-section search (f64). Hand candidate + LLM.
        "opt-gss" => Some(Example {
            name: "opt-gss",
            lang: Lang::Cpp,
            source: "examples/opt/gss.cpp".into(),
            fn_name: "gss",
            signature: f64s(3),
            profile: Profile::OptGss,
            gen: vectors::gss_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/opt/Gss.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-opt-gss" => Some(Example {
            name: "cpp-opt-gss",
            lang: Lang::Cpp,
            source: "examples/opt/gss.cpp".into(),
            fn_name: "gss",
            signature: f64s(3),
            profile: Profile::OptGss,
            gen: vectors::gss_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // multi-D WITH gradient: fixed-step gradient descent (f64).
        "opt-gd" => Some(Example {
            name: "opt-gd",
            lang: Lang::Cpp,
            source: "examples/opt/gd.cpp".into(),
            fn_name: "gd",
            signature: f64s(3),
            profile: Profile::OptGd,
            gen: vectors::gd_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/opt/Gd.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-opt-gd" => Some(Example {
            name: "cpp-opt-gd",
            lang: Lang::Cpp,
            source: "examples/opt/gd.cpp".into(),
            fn_name: "gd",
            signature: f64s(3),
            profile: Profile::OptGd,
            gen: vectors::gd_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        // derivative-free (à la NLOpt's local no-derivative family):
        // Hooke–Jeeves pattern search (f64).
        "opt-hj" => Some(Example {
            name: "opt-hj",
            lang: Lang::Cpp,
            source: "examples/opt/hj.cpp".into(),
            fn_name: "hooke_jeeves",
            signature: f64s(3),
            profile: Profile::OptHj,
            gen: vectors::hj_vectors,
            frontend: Frontend::Prewritten {
                runner: "examples/opt/Hj.lean".into(),
                lean_path: lean_lib(),
            },
            proof_frag: None,
        }),
        "cpp-opt-hj" => Some(Example {
            name: "cpp-opt-hj",
            lang: Lang::Cpp,
            source: "examples/opt/hj.cpp".into(),
            fn_name: "hooke_jeeves",
            signature: f64s(3),
            profile: Profile::OptHj,
            gen: vectors::hj_vectors,
            frontend: Frontend::Llm { max_iters: 4 },
            proof_frag: None,
        }),
        _ => None,
    }
}
