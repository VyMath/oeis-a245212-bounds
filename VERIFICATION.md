# Independent Verification Record

## Lean 4 Clean-Room Verification (Part I)
- **Toolchain:** `leanprover/lean4:v4.37.1` + Mathlib4 (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- **Clean-room build:** Rebuilt `MathProof.OEISA245212` from scratch with zero precompiled `MathProof/*.olean` files. Full log in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`.
- **Axioms:** All 11 top-level theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Zero-Float C++/GMP & Pure-Python Verification (Part II)
- `scripts/prove_a245212.cpp` compiles with 0 warnings (`g++ -O3 -fopenmp -Wall -Wextra -std=c++17 -lgmp -lgmpxx`), runs with pure-integer Q20 `u128` log2 bounds + exact `mpz_class` cross-multiplication (zero floating-point pruning), completing all 55 suites with `GRAND TOTAL NON-POWER-OF-2 SOLUTIONS = 0` (`scripts/proof_master.log`).
- `scripts/verify.py` (log in [`verification/verify_py.log`](verification/verify_py.log)): 7/7 checks pass in exact `fractions.Fraction` + `SymPy`, including pure-Python re-proofs of $(a=0, r=3)$ and $(a \in \{1,3,5,7\}, r=2)$ plus inductive-chain audit of `proof_master.log`.
