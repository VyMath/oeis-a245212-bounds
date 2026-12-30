# Changelog

## [1.0.1] - 2026-12-30
- Transferred repository from `Vvynot/oeis-a245212-bounds` to `VyMath/oeis-a245212-bounds` (GitHub permanently redirects the original URL; full commit and prior release history preserved unchanged).
- Added `.zenodo.json` (`upload_type: "software"`, MIT license, scope boundaries, provenance, and AI-role disclosure) and updated `CITATION.cff` / `README.md` / `REPRODUCIBILITY.md` to canonical `VyMath` URLs for permanent Zenodo DOI archival.
- Regenerated `SHA256SUMS`. No changes to Lean 4 proofs, C++ provers/verifiers, or mathematical theorems.

## [1.0.0] - 2026-12-29
- Initial public archival release:
  - Pure-kernel Lean 4 formalization of Tier-1 analytic Theorems A–E (`lean/MathProof/OEISA245212.lean`, 952 lines, `0 sorry`, `0 native_decide`, standard axioms only).
  - Hardened zero-float integer Q20 / GMP C++ branch-and-bound prover (`scripts/prove_a245212.cpp`, 0 warnings) certifying all 55 unconditional zero-solution cases (`scripts/proof_master.log`).
  - Independent pure-Python exact `Fraction` verifier (`scripts/verify.py`), standardized 10-file evidence suite, clean-room build logs, and GitHub Actions CI.
