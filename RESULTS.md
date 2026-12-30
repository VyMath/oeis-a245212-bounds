# Mathematical Results Statement

## Problem
For $n \ge 1$, define $a(n) = 2n\tau(n) - \sum_{d \mid n} d\tau(d)$ (OEIS A245212), where $\tau(n) = \sigma_0(n)$ and $\sigma(n) = \sigma_1(n)$. Conjecture (Jaroslav Krizek (2014); `FormalConjectures/OEIS/245212.lean`): $a(n) = \sigma(n) \iff \exists k \ge 0,\; n = 2^k$. Status: **Open in general**.

## Previous State of Knowledge
- **Ray Tian (Nov 30, 2026, Zenodo `10.5281/zenodo.24670719`, GitHub `Math-Eray/001`):** Proved the $2^k$ direction, the prime-power case $\omega(n) = 1$, and checked $n \le 2 \times 10^7$ (Lean 4 formalized).
- **Yi Yu (NYU, Dec 3, 2026, Zenodo `10.5281/zenodo.24770355`, `24803686`, `24803684`):** Proved *effective finiteness* (existence of a terminating enumeration algorithm) on fixed prime sets $S$, under bounded multiplicities outside $S$, and for odd $n > 1$ with $\omega(n) \le 4$ — explicitly noting: *"Neither result shows that its list is empty, and the full problem remains open."*

## Exact Theorems
### Part I — Pure-Analytic Theorems (Formally Verified in Lean 4, `lean/MathProof/OEISA245212.lean`, 952 lines)
All 11 theorems below are formally proved in Lean 4 (`0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`):
- `isA245212Solution_iff`: Subtraction-free equivalence $2n\tau(n) = (\sum_{d\mid n} d\tau(d)) + \sigma(n)$.
- `isA245212Solution_two_pow`: Every $2^k$ is a solution.
- `no_solution_two_pow_mul_odd_squarefree`, `no_solution_squarefree_gt_two`, `no_solution_two_pow_mul_odd_squarefree_sq`, `even_solution_two_pow_dvd_g_sub_sigma` (Theorem A).
- `no_solution_two_pow_mul_odd_prime_pow` (Theorem B: $\omega_{\text{odd}}(n) = 1$).
- `no_solution_omega_le_two` (Theorem C: all even and odd non-powers-of-two with $\omega(n) \le 2$).
- `v2_le_two_mul_odd_prime_sub_one` (Theorem D: $v_2(n) \le 2q - 1$ for every odd prime $q \mid n$).
- `prime_pow_dvd_g_sub_sigma`, `prime_pow_g_sub_sigma_ne_zero` (Theorem E).

### Part II — Certified Unconditional Zero-Solution Theorems (Zero-Float C++/GMP Branch-and-Bound, `scripts/prove_a245212.cpp` + `scripts/proof_master.log`, NOT in Lean 4)
Using Theorem F/F+ rational-tail pruning with 100% pure-integer Q20 `u128` log2 bounds and exact GMP `mpz_class` cross-multiplication (zero floating-point pruning anywhere, 55 certified suites completing in ~58s on 4 CPU threads):
1. **Theorem 2:** No odd solution $n > 1$ with $\omega(n) \le 4$ (arbitrary primes, arbitrary multiplicities; $a=0, r=4$: 10,093,309 nodes, 0 solutions).
2. **Theorem 3:** No non-power-of-two solution (even or odd, arbitrary multiplicities) with $\omega(n) \le 4$ and $3 \mid n$ or $5 \mid n$.
3. **Theorem 4:** No non-power-of-two solution with $\omega(n) \le 3$ and smallest odd prime $\le 19$, or with $\omega(n) \le 3$ and $0 \le v_2(n) \le 21$.
4. **Theorem 5:** No non-power-of-two solution with $\omega(n) \le 4$ and $v_2(n) \in \{0, 1, 2, 3, 4, 5, 7, 8\}$.

## Formal Verification Scope & Computational Evidence
- **Lean 4:** Formally verifies all of Part I (`OEISA245212.lean`, 952 lines, clean-room rebuilt from scratch).
- **C++/GMP (`scripts/prove_a245212.cpp`):** Compiles with 0 warnings (`-Wall -Wextra -std=c++17`), zero floating-point pruning, runs in ~58s on 4 threads (`scripts/proof_master.log`).
- **Independent Python verifier (`scripts/verify.py`):** 7/7 checks pass in exact `fractions.Fraction` + `SymPy`, including pure-Python re-proofs of $(a=0, r=3)$ and $(a \in \{1, 3, 5, 7\}, r=2)$ plus inductive-chain audit of all 55 records in `proof_master.log`. Note: the 10.09M-node case $(a=0, r=4)$ is verified by the zero-float C++/GMP prover, not re-executed in pure Python or Lean 4.

## Limitations
- The full OEIS A245212 conjecture ($\omega(n) \ge 5$, and e.g. $a = 6, p_{\min} = 7$ at $\omega(n) = 4$) remains **open**.
- Part II computational branch-and-bound bounds rely on the audited zero-float C++/GMP prover `prove_a245212.cpp` rather than Lean 4 kernel certificates.

## References
1. Jaroslav Krizek, OEIS sequence A245212 (2014): https://oeis.org/A245212.
2. Google DeepMind, `FormalConjectures/OEIS/245212.lean`: https://github.com/google-deepmind/formal-conjectures.
3. R. Tian, Zenodo doi:10.5281/zenodo.24670719 (2026-11-30).
4. Y. Yu, Zenodo doi:10.5281/zenodo.24770355, doi:10.5281/zenodo.24803686, doi:10.5281/zenodo.24803684 (2026-12-03).

## Date of Public Disclosure
- Initial public GitHub release (`v1.0.0`): **2026-12-29 UTC**.


## Original Sequence Author vs. Conjecture Attribution (`v1.1.0`)
- **Original sequence author:** **Jaroslav Krizek** (`Jul 23, 2014`, OEIS [A245212](https://oeis.org/A245212), live revision `#28` as of `2026-12-30`; earlier `v1.0.0`/`v1.0.1` text erroneously wrote `M. Krizek`).
- **Conjecture attribution:** The comment line `"Conjecture: a(n) = sigma(n) iff n is a power of 2 (A000079)."` appears as an unsigned `%C` entry directly inside Jaroslav Krizek's OEIS A245212 record (carrying no separate contributor signature in the public OEIS view). No separate unverified conjecture proposer is claimed here; the full OEIS A245212 conjecture remains **open**.
- **AI & Review Disclosure:** Analytic proofs, Lean 4 formalization (Part I, 952 lines, 11 theorems), zero-float Q20/GMP branch-and-bound software (Part II, 55 suites, outside Lean), and audits were primarily performed by AI agents under human project organization and maintenance (`Haotian Wang`); no external human mathematician peer review has occurred. Prior-art absence within searched channels up to `2026-12-30 UTC` does not establish global nonexistence.
