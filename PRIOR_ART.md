# Prior-Art Audit and Originality Record

Audit date: **2026-12-29 UTC**.

| Result / Theorem | Category | Closest Prior Work | Source URL & Earliest Verifiable Date | Actual Incremental Contribution | Remaining Priority Risk |
|---|---|---|---|---|---|
| Part I Analytic Obstructions (Theorems A, B, C, D, E) — Lean 4 verified | **A / B** (Substantial novel analytic obstructions beyond $\omega=1$) | R. Tian (`2026-11-30`, proved $2^k$ direction & $\omega(n)=1$ only) | https://doi.org/10.5281/zenodo.24670719 (`2026-11-30`) | Extends beyond $\omega(n)=1$ to all $2^a m$, $2^a m^2$ (odd squarefree $m$), $\omega_{\text{odd}}=1$, all $\omega(n)\le 2$ (even & odd), tight $v_2(n) \le 2q-1$, and exact divisibility Theorem E — all Lean 4 verified | Low |
| Part II Zero-Solution Theorems (no odd $\omega \le 4$; no $\omega \le 4$ with $3\mid n$ or $5\mid n$; no $\omega\le 3$ with $p_{\min}\le 19$ or $v_2\le 21$; no $\omega\le 4$ with $v_2\in\{0..5,7,8\}$) | **B** (Substantial novel unconditional zero-solution theorems) | Y. Yu (`2026-12-03`, effective finiteness algorithm for odd $\omega \le 4$ explicitly leaving emptiness open) | https://doi.org/10.5281/zenodo.24803684 (`2026-12-03`) | Directly empties Yi Yu's odd $\omega \le 4$ list and extends to even & odd cases with arbitrary prime multiplicities using zero-float Q20/GMP branch-and-bound | Low–moderate (fast-moving Dec 2026 `formal-conjectures` problem) |
| $2^k$ sufficiency (`isA245212Solution_two_pow`) | **D** (Known prior art, re-formalized here for completeness) | Krizek (2014); R. Tian (`2026-11-30`) | https://oeis.org/A245212 | Included for self-contained Lean 4 interface | None |

## Search Coverage
Checked: OEIS A245212, `google-deepmind/formal-conjectures`, Zenodo (`24670719`, `24770355`, `24803686`, `24803684`), GitHub (`Math-Eray/001`, global search), arXiv, OpenAlex, Crossref, zbMATH, `lefttosolve.com`, and `the-omega-institute/trureturing`.
