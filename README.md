# Analytic Obstructions and Unconditional Zero-Solution Bounds for OEIS A245212

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25777484.svg)](https://doi.org/10.5281/zenodo.25777484)

OEIS **A245212** (Jaroslav Krizek (2014); formalized as an open conjecture in `google-deepmind/formal-conjectures`, `FormalConjectures/OEIS/245212.lean`) asks whether the equation
$$2 n \tau(n) - \sum_{d \mid n} d \tau(d) = \sigma(n)$$
holds if and only if $n = 2^k$ ($k \ge 0$). The full conjecture remains **open**.

This repository provides two cleanly separated layers of verified progress:
1. **Lean 4 Kernel-Verified Pure-Analytic Theorems (`lean/MathProof/OEISA245212.lean`, 952 lines, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - `isA245212Solution_two_pow`: Every $n = 2^k$ is a solution.
   - **Theorem A (`no_solution_two_pow_mul_odd_squarefree`, `no_solution_squarefree_gt_two`, `no_solution_two_pow_mul_odd_squarefree_sq`, `even_solution_two_pow_dvd_g_sub_sigma`):** No solution of the form $2^a m$ or $2^a m^2$ for any odd squarefree $m > 1$ (in particular, no squarefree $n > 2$), and $2^{a+1} \mid (g(m) - \sigma(m))$ for every even solution $n = 2^a m$.
   - **Theorem B (`no_solution_two_pow_mul_odd_prime_pow`):** No solution of the form $2^a p^e$ ($a \ge 0$, odd prime $p$, $e \ge 1$).
   - **Theorem C (`no_solution_omega_le_two`):** No non-power-of-two solution (even or odd) with $\omega(n) \le 2$.
   - **Theorem D (`v2_le_two_mul_odd_prime_sub_one`):** Every even non-power-of-two solution $n = 2^a m$ satisfies $v_2(n) \le 2q - 1$ for every odd prime $q \mid m$.
   - **Theorem E (`prime_pow_dvd_g_sub_sigma`):** Exact divisibility $p^e \mid (g(M) - \sigma(M)(p - 1))$ for $\gcd(M, p) = 1$.
2. **Unconditional Certified Zero-Solution Theorems (Zero-Float Integer Q20 / GMP C++ Prover `scripts/prove_a245212.cpp` + Independent Pure-Python `Fraction` Verifier `scripts/verify.py`, NOT formalized in Lean 4):**
   - **No odd solution $n > 1$ with $\omega(n) \le 4$** (arbitrary primes, arbitrary multiplicities) — directly emptying the finite list left open by Yi Yu (Dec 3, 2026, Zenodo `10.5281/zenodo.24803684`).
   - **No even or odd non-power-of-two solution with $\omega(n) \le 4$ and $3 \mid n$ or $5 \mid n$** (arbitrary multiplicities).
   - **No non-power-of-two solution with $\omega(n) \le 3$ and $p_{\min}(n_{\text{odd}}) \le 19$, or with $\omega(n) \le 3$ and $0 \le v_2(n) \le 21$**.
   - **No non-power-of-two solution with $\omega(n) \le 4$ and $v_2(n) \in \{0, 1, 2, 3, 4, 5, 7, 8\}$**.

## Key Documents
- [`RESULTS.md`](RESULTS.md) — Exact statements, proof mechanisms, Lean vs C++ verification boundary, and limitations.
- [`PRIOR_ART.md`](PRIOR_ART.md) — Detailed comparison against Ray Tian (Nov 30, 2026) and Yi Yu (Dec 3, 2026).
- [`VERIFICATION.md`](VERIFICATION.md) — Clean-room Lean 4 build, `#print axioms`, and zero-float C++ / pure-Python verification logs.
- [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) — Independent build and verification commands.
- [`CHANGELOG.md`](CHANGELOG.md), [`AUTHORS.md`](AUTHORS.md), [`SHA256SUMS`](SHA256SUMS).
