import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# OEIS A245212: Pure-Analytic Structural Theorems (Theorems A–E)

This module formally verifies the Tier-1 pure-analytic structural theorems for the
**OEIS A245212 conjecture**, which asks whether
$$2 n \tau(n) - \sum_{d \mid n} d \tau(d) = \sigma(n)$$
holds if and only if $n = 2^k$ for some $k \in \mathbb{N}$, where
$\tau(n) = |\mathrm{divisors}(n)|$ and $\sigma(n) = \sum_{d \mid n} d$.

## Main Results

* `isA245212Solution_iff`: Subtraction-free characterization
  `IsA245212Solution n ↔ 1 ≤ n ∧ 2 * n * n.divisors.card = (∑ d ∈ n.divisors, d * d.divisors.card) + ∑ d ∈ n.divisors, d`.
* `isA245212Solution_two_pow`: Every power of two `2 ^ k` is a solution.
* **Theorem A (2-adic / parity obstructions):**
  - `no_solution_two_pow_mul_odd_squarefree`: No `2 ^ a * m` with `m > 1` odd and squarefree.
  - `no_solution_squarefree_gt_two`: No squarefree `n > 2`.
  - `no_solution_two_pow_mul_odd_squarefree_sq`: No `2 ^ a * m ^ 2` with `m > 1` odd and squarefree.
  - `even_solution_two_pow_dvd_g_sub_sigma`: For `a ≥ 1` and odd `m`, `2 ^ (a + 1) ∣ g(m) - σ(m)`.
* **Theorem B (`no_solution_two_pow_mul_odd_prime_pow`):**
  No `2 ^ a * p ^ e` with `p` an odd prime and `e ≥ 1`.
* **Theorem C (`no_solution_omega_le_two`):**
  No non-power-of-two `n ≥ 1` with `n.primeFactors.card ≤ 2` (both even and odd).
* **Theorem D (`v2_le_two_mul_odd_prime_sub_one`):**
  If `2 ^ a * m` is a solution with `1 ≤ a`, `Odd m`, and odd prime `q ∣ m`, then `a ≤ 2 * q - 1`.
* **Theorem E (`prime_pow_dvd_g_sub_sigma` & `prime_pow_g_sub_sigma_ne_zero`):**
  If `M * p ^ e` is a solution with `Nat.Coprime M p`, `p.Prime`, then
  `(p : ℤ) ^ e ∣ (gSum M : ℤ) - (sig M : ℤ) * ((p : ℤ) - 1)`, and the difference is nonzero
  whenever `M` is not itself a solution.
-/

namespace OEISA245212

open Finset

/-! ## Section 1: Core Definitions & Subtraction-Free Equivalence -/

/-- Divisor count $\tau(n) = |\mathrm{divisors}(n)|$. -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- Sum of divisors $\sigma(n) = \sum_{d \mid n} d$. -/
def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Weighted divisor sum $g(n) = \sum_{d \mid n} d \tau(d)$. -/
def gSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

/-- OEIS A245212 sequence value $2 n \tau(n) - \sum_{d \mid n} d \tau(d)$. -/
def a245212 (n : ℕ) : ℕ :=
  2 * n * n.divisors.card - ∑ d ∈ n.divisors, d * d.divisors.card

/-- Predicate stating that `n ≥ 1` satisfies the OEIS A245212 equation `a245212 n = σ(n)`. -/
def IsA245212Solution (n : ℕ) : Prop :=
  1 ≤ n ∧ a245212 n = ∑ d ∈ n.divisors, d

lemma tau_eq_sigma_zero (n : ℕ) : tau n = ArithmeticFunction.sigma 0 n := by
  simp [tau, ArithmeticFunction.sigma_apply]

lemma sig_eq_sigma_one (n : ℕ) : sig n = ArithmeticFunction.sigma 1 n := by
  simp [sig, ArithmeticFunction.sigma_apply]

lemma sig_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sig n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1

lemma n_mul_tau_le_gSum {n : ℕ} (hn : 1 ≤ n) : n * tau n ≤ gSum n := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  exact Finset.single_le_sum (f := fun d : ℕ => d * d.divisors.card) (fun _ _ => Nat.zero_le _) hmem

/-- Subtraction-free characterization of `IsA245212Solution` (zero `Nat` underflow ambiguity). -/
theorem isA245212Solution_iff (n : ℕ) :
    IsA245212Solution n ↔
      1 ≤ n ∧ 2 * n * n.divisors.card =
        (∑ d ∈ n.divisors, d * d.divisors.card) + ∑ d ∈ n.divisors, d := by
  constructor
  · rintro ⟨hn, heq⟩
    have hsig : 1 ≤ ∑ d ∈ n.divisors, d := sig_pos_of_pos hn
    dsimp only [a245212] at heq
    refine ⟨hn, ?_⟩
    omega
  · rintro ⟨hn, heq⟩
    refine ⟨hn, ?_⟩
    dsimp only [a245212]
    omega

lemma isA245212Solution_iff_defs (n : ℕ) :
    IsA245212Solution n ↔ 1 ≤ n ∧ 2 * n * tau n = gSum n + sig n :=
  isA245212Solution_iff n

/-! ## Section 2: Multiplicativity & Exact Prime-Power Identities -/

lemma tau_one : tau 1 = 1 := by simp [tau]
lemma sig_one : sig 1 = 1 := by simp [sig]
lemma gSum_one : gSum 1 = 1 := by simp [gSum]

lemma tau_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    tau (m * n) = tau m * tau n := by
  simp only [tau_eq_sigma_zero]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

lemma sig_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    sig (m * n) = sig m * sig n := by
  simp only [sig_eq_sigma_one]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

lemma gSum_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    gSum (m * n) = gSum m * gSum n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [gSum]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [gSum]
  unfold gSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy), mul_ne_zero hm0 hn0⟩
  · intro xy₁ hxy₁ xy₂ hxy₂ heq
    rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hxy₂ with ⟨hx₂, hy₂⟩
    have hcop₁₂ : Nat.Coprime xy₁.1 xy₂.2 :=
      h.coprime_dvd_left (Nat.dvd_of_mem_divisors hx₁) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hy₂)
    have hcop₂₁ : Nat.Coprime xy₂.1 xy₁.2 :=
      h.coprime_dvd_left (Nat.dvd_of_mem_divisors hx₂) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hy₁)
    have hx₁_dvd : xy₁.1 ∣ xy₂.1 := hcop₁₂.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩
    have hx₂_dvd : xy₂.1 ∣ xy₁.1 := hcop₂₁.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩
    have hx_eq : xy₁.1 = xy₂.1 := Nat.dvd_antisymm hx₁_dvd hx₂_dvd
    have hx₁_pos : xy₁.1 ≠ 0 := Nat.pos_of_mem_divisors hx₁ |>.ne'
    have hy_eq : xy₁.2 = xy₂.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx₁_pos) (by rwa [← hx_eq] at heq)
    exact Prod.ext hx_eq hy_eq
  · intro d hd
    have hdm : d ∣ m * n := Nat.dvd_of_mem_divisors hd
    obtain ⟨x, y, hxm, hyn, rfl⟩ := Nat.dvd_mul.mp hdm
    refine ⟨(x, y), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hxm, hm0⟩, Nat.mem_divisors.mpr ⟨hyn, hn0⟩⟩, rfl⟩
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hcop : Nat.Coprime xy.1 xy.2 :=
      h.coprime_dvd_left (Nat.dvd_of_mem_divisors hx) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hy)
    have hcard : (xy.1 * xy.2).divisors.card = xy.1.divisors.card * xy.2.divisors.card :=
      tau_mul_of_coprime hcop
    rw [hcard]
    ring

lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p ^ e) = e + 1 := by
  simp [tau, Nat.divisors_prime_pow hp]

lemma sig_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sig (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  simp [sig, Nat.divisors_prime_pow hp]

lemma gSum_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gSum (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j * (j + 1) := by
  unfold gSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hcard : (p ^ j).divisors.card = j + 1 := tau_prime_pow hp j
  rw [hcard]

lemma sig_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sig (p ^ (e + 1)) = sig (p ^ e) + p ^ (e + 1) := by
  rw [sig_prime_pow hp, sig_prime_pow hp, Finset.sum_range_succ]

lemma gSum_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gSum (p ^ (e + 1)) = gSum (p ^ e) + p ^ (e + 1) * (e + 2) := by
  rw [gSum_prime_pow hp, gSum_prime_pow hp, Finset.sum_range_succ]

/-- Exact prime-power identity for $\sigma(p^e)$: $(p - 1)\sigma(p^e) + 1 = p^{e+1}$. -/
lemma sig_prime_pow_mul_pred {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * sig (p ^ e) + 1 = p ^ (e + 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  induction e with
  | zero =>
    simp [sig_one]
    omega
  | succ e ih =>
    rw [sig_prime_pow_succ hp]
    zify [hp1] at ih ⊢
    calc
      ((p : ℤ) - 1) * ((sig (p ^ e) : ℤ) + (p : ℤ) ^ (e + 1)) + 1
          = (((p : ℤ) - 1) * (sig (p ^ e) : ℤ) + 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (e + 1) := by ring
      _ = (p : ℤ) ^ (e + 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (e + 1) := by rw [ih]
      _ = (p : ℤ) ^ (e + 1 + 1) := by ring

/-- Exact prime-power identity for $g(p^e)$: $(p - 1) g(p^e) + \sigma(p^e) = (e + 1) p^{e+1}$. -/
lemma gSum_prime_pow_mul_pred {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * gSum (p ^ e) + sig (p ^ e) = (e + 1) * p ^ (e + 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  induction e with
  | zero =>
    simp [gSum_one, sig_one]
    omega
  | succ e ih =>
    rw [gSum_prime_pow_succ hp, sig_prime_pow_succ hp]
    zify [hp1] at ih ⊢
    calc
      ((p : ℤ) - 1) * ((gSum (p ^ e) : ℤ) + (p : ℤ) ^ (e + 1) * ((e : ℤ) + 2)) +
          ((sig (p ^ e) : ℤ) + (p : ℤ) ^ (e + 1))
          = (((p : ℤ) - 1) * (gSum (p ^ e) : ℤ) + (sig (p ^ e) : ℤ)) +
            (((p : ℤ) - 1) * ((e : ℤ) + 2) + 1) * (p : ℤ) ^ (e + 1) := by ring
      _ = ((e : ℤ) + 1) * (p : ℤ) ^ (e + 1) +
            (((p : ℤ) - 1) * ((e : ℤ) + 2) + 1) * (p : ℤ) ^ (e + 1) := by rw [ih]
      _ = ((e : ℤ) + 1 + 1) * (p : ℤ) ^ (e + 1 + 1) := by ring

lemma sig_prime_pow_int {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p : ℤ) - 1) * (sig (p ^ e) : ℤ) = (p : ℤ) ^ (e + 1) - 1 := by
  have h := sig_prime_pow_mul_pred hp e
  have hp1 : 1 ≤ p := hp.one_le
  zify [hp1] at h
  linarith

lemma gSum_prime_pow_int {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p : ℤ) - 1) * (gSum (p ^ e) : ℤ) = ((e : ℤ) + 1) * (p : ℤ) ^ (e + 1) - (sig (p ^ e) : ℤ) := by
  have h := gSum_prime_pow_mul_pred hp e
  have hp1 : 1 ≤ p := hp.one_le
  zify [hp1] at h
  linarith

lemma gSum_prime_pow_mul_sq_int {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (gSum (p ^ e) : ℤ) =
      (((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * (p : ℤ) ^ (e + 1) + 1 := by
  have hs := sig_prime_pow_int hp e
  have hg := gSum_prime_pow_int hp e
  calc
    ((p : ℤ) - 1) ^ 2 * (gSum (p ^ e) : ℤ)
        = ((p : ℤ) - 1) * (((p : ℤ) - 1) * (gSum (p ^ e) : ℤ)) := by ring
    _ = ((p : ℤ) - 1) * (((e : ℤ) + 1) * (p : ℤ) ^ (e + 1) - (sig (p ^ e) : ℤ)) := by rw [hg]
    _ = ((e : ℤ) + 1) * ((p : ℤ) - 1) * (p : ℤ) ^ (e + 1) - ((p : ℤ) - 1) * (sig (p ^ e) : ℤ) := by ring
    _ = ((e : ℤ) + 1) * ((p : ℤ) - 1) * (p : ℤ) ^ (e + 1) - ((p : ℤ) ^ (e + 1) - 1) := by rw [hs]
    _ = (((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * (p : ℤ) ^ (e + 1) + 1 := by ring

lemma sig_two_pow (k : ℕ) : sig (2 ^ k) + 1 = 2 ^ (k + 1) := by
  have h := sig_prime_pow_mul_pred Nat.prime_two k
  simpa using h

lemma gSum_two_pow (k : ℕ) : gSum (2 ^ k) = k * 2 ^ (k + 1) + 1 := by
  have hs := sig_two_pow k
  have hg := gSum_prime_pow_mul_pred Nat.prime_two k
  simp only [Nat.reduceSub, one_mul] at hg
  zify at hs hg ⊢
  linarith

/-- Every power of two `2 ^ k` is a solution to OEIS A245212. -/
theorem isA245212Solution_two_pow (k : ℕ) : IsA245212Solution (2 ^ k) := by
  rw [isA245212Solution_iff_defs]
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  rw [tau_prime_pow Nat.prime_two k]
  have hg := gSum_prime_pow_mul_pred Nat.prime_two k
  simp only [Nat.reduceSub, one_mul] at hg
  calc
    2 * 2 ^ k * (k + 1) = (k + 1) * 2 ^ (k + 1) := by ring
    _ = gSum (2 ^ k) + sig (2 ^ k) := hg.symm

/-! ## Section 3: Theorem A (Parity & 2-adic Obstructions) -/

lemma odd_gSum_two_pow (a : ℕ) : Odd (gSum (2 ^ a)) := by
  rw [gSum_two_pow]
  refine ⟨a * 2 ^ a, ?_⟩
  ring

lemma odd_sig_two_pow (a : ℕ) : Odd (sig (2 ^ a)) := by
  have hs := sig_two_pow a
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
  refine ⟨2 ^ a - 1, ?_⟩
  have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  omega

lemma gSum_prime (p : ℕ) (hp : p.Prime) : gSum p = 1 + 2 * p := by
  have h := gSum_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at h
  linarith

lemma sig_prime (p : ℕ) (hp : p.Prime) : sig p = 1 + p := by
  have h := sig_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at h
  linarith

lemma gSum_prime_sq (p : ℕ) (hp : p.Prime) : gSum (p ^ 2) = 1 + 2 * p + 3 * p ^ 2 := by
  have h := gSum_prime_pow hp 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linarith

lemma sig_prime_sq (p : ℕ) (hp : p.Prime) : sig (p ^ 2) = 1 + p + p ^ 2 := by
  have h := sig_prime_pow hp 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linarith

lemma odd_gSum_of_odd_squarefree {m : ℕ} (hm_odd : Odd m) (hm_sq : Squarefree m) :
    Odd (gSum m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [gSum_one]; exact odd_one
    · have hm0 : m ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd 0) hm_odd
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨k, rfl⟩ := hpm
      have hcop : Nat.Coprime p k := by
        rw [hp.coprime_iff_not_dvd]
        intro hpk
        have hp2 : p * p ∣ p * k := mul_dvd_mul_left p hpk
        exact hp.not_isUnit (hm_sq p hp2)
      have hk_odd : Odd k := (Nat.odd_mul.mp hm_odd).2
      have hk_sq : Squarefree k := hm_sq.squarefree_of_dvd (dvd_mul_left k p)
      have hk_lt : k < p * k := by
        have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
        exact lt_mul_of_one_lt_left hk0 hp.one_lt
      rw [gSum_mul_of_coprime hcop, gSum_prime p hp]
      refine Odd.mul ⟨p, by ring⟩ (ih k hk_lt hk_odd hk_sq)

lemma even_sig_of_odd_squarefree_gt_one {m : ℕ} (hm_gt : 1 < m) (hm_odd : Odd m)
    (hm_sq : Squarefree m) : Even (sig m) := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨k, rfl⟩ := hpm
  have hcop : Nat.Coprime p k := by
    rw [hp.coprime_iff_not_dvd]
    intro hpk
    exact hp.not_isUnit (hm_sq p (mul_dvd_mul_left p hpk))
  have hp_odd : Odd p := (Nat.odd_mul.mp hm_odd).1
  rw [sig_mul_of_coprime hcop, sig_prime p hp]
  have hp1_even : Even (1 + p) := by
    obtain ⟨t, ht⟩ := hp_odd
    exact ⟨t + 1, by omega⟩
  exact Even.mul_right hp1_even _

/-- **Theorem A (Squarefree-odd-part obstruction):** No `2 ^ a * m` with `m > 1` odd and
squarefree is a solution to OEIS A245212. -/
theorem no_solution_two_pow_mul_odd_squarefree (a : ℕ) {m : ℕ}
    (hm_gt : 1 < m) (hm_odd : Odd m) (hm_sq : Squarefree m) :
    ¬ IsA245212Solution (2 ^ a * m) := by
  intro hsol
  rw [isA245212Solution_iff_defs] at hsol
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2m
      obtain ⟨k, hk⟩ := h2m
      obtain ⟨t, ht⟩ := hm_odd
      omega)).pow_left a
  have heq := hsol.2
  rw [gSum_mul_of_coprime hcop, sig_mul_of_coprime hcop] at heq
  have hlhs : Even (2 * (2 ^ a * m) * tau (2 ^ a * m)) := ⟨(2 ^ a * m) * tau (2 ^ a * m), by ring⟩
  have hg_odd : Odd (gSum (2 ^ a) * gSum m) :=
    (odd_gSum_two_pow a).mul (odd_gSum_of_odd_squarefree hm_odd hm_sq)
  have hs_even : Even (sig (2 ^ a) * sig m) :=
    (even_sig_of_odd_squarefree_gt_one hm_gt hm_odd hm_sq).mul_left _
  have hrhs_odd : Odd (gSum (2 ^ a) * gSum m + sig (2 ^ a) * sig m) := hg_odd.add_even hs_even
  rw [← heq] at hrhs_odd
  exact (Nat.not_even_iff_odd.mpr hrhs_odd) hlhs

/-- **Theorem A corollary:** No squarefree integer `n > 2` is a solution to OEIS A245212. -/
theorem no_solution_squarefree_gt_two {n : ℕ} (hn : 2 < n) (hsq : Squarefree n) :
    ¬ IsA245212Solution n := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm_gt : 1 < m := by omega
    have hm_sq : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m 2)
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      exact Nat.prime_two.not_isUnit (hsq 2 (mul_dvd_mul_left 2 h2m))
    simpa [pow_one] using no_solution_two_pow_mul_odd_squarefree 1 hm_gt hm_odd hm_sq
  · have hn_odd : Odd n := by
      rw [Nat.odd_iff]
      omega
    simpa using no_solution_two_pow_mul_odd_squarefree 0 (by omega) hn_odd hsq

lemma odd_sig_sq_of_odd_squarefree {m : ℕ} (hm_odd : Odd m) (hm_sq : Squarefree m) :
    Odd (sig (m ^ 2)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [sig_one]
    · have hm0 : m ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd 0) hm_odd
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨k, rfl⟩ := hpm
      have hcop : Nat.Coprime p k := by
        rw [hp.coprime_iff_not_dvd]
        intro hpk
        exact hp.not_isUnit (hm_sq p (mul_dvd_mul_left p hpk))
      have hp_odd : Odd p := (Nat.odd_mul.mp hm_odd).1
      have hk_odd : Odd k := (Nat.odd_mul.mp hm_odd).2
      have hk_sq : Squarefree k := hm_sq.squarefree_of_dvd (dvd_mul_left k p)
      have hk_lt : k < p * k := by
        have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
        exact lt_mul_of_one_lt_left hk0 hp.one_lt
      rw [mul_pow, sig_mul_of_coprime (hcop.pow 2 2), sig_prime_sq p hp]
      have hp2_odd : Odd (1 + p + p ^ 2) := by
        obtain ⟨t, ht⟩ := hp_odd
        refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
        rw [ht]; ring
      exact hp2_odd.mul (ih k hk_lt hk_odd hk_sq)

lemma even_gSum_sq_of_odd_squarefree_gt_one {m : ℕ} (hm_gt : 1 < m) (hm_odd : Odd m)
    (hm_sq : Squarefree m) : Even (gSum (m ^ 2)) := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨k, rfl⟩ := hpm
  have hcop : Nat.Coprime p k := by
    rw [hp.coprime_iff_not_dvd]
    intro hpk
    exact hp.not_isUnit (hm_sq p (mul_dvd_mul_left p hpk))
  have hp_odd : Odd p := (Nat.odd_mul.mp hm_odd).1
  rw [mul_pow, gSum_mul_of_coprime (hcop.pow 2 2), gSum_prime_sq p hp]
  have hgp2_even : Even (1 + 2 * p + 3 * p ^ 2) := by
    obtain ⟨t, ht⟩ := hp_odd
    refine ⟨6 * t ^ 2 + 8 * t + 3, ?_⟩
    rw [ht]; ring
  exact hgp2_even.mul_right _

/-- **Theorem A (Squarefree-squared obstruction):** No `2 ^ a * m ^ 2` with `m > 1` odd and
squarefree is a solution to OEIS A245212. -/
theorem no_solution_two_pow_mul_odd_squarefree_sq (a : ℕ) {m : ℕ}
    (hm_gt : 1 < m) (hm_odd : Odd m) (hm_sq : Squarefree m) :
    ¬ IsA245212Solution (2 ^ a * m ^ 2) := by
  intro hsol
  rw [isA245212Solution_iff_defs] at hsol
  have hm2_odd : Odd (m ^ 2) := hm_odd.pow
  have hcop : Nat.Coprime (2 ^ a) (m ^ 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2m
      obtain ⟨k, hk⟩ := h2m
      obtain ⟨t, ht⟩ := hm2_odd
      omega)).pow_left a
  have heq := hsol.2
  rw [gSum_mul_of_coprime hcop, sig_mul_of_coprime hcop] at heq
  have hlhs : Even (2 * (2 ^ a * m ^ 2) * tau (2 ^ a * m ^ 2)) :=
    ⟨(2 ^ a * m ^ 2) * tau (2 ^ a * m ^ 2), by ring⟩
  have hg_even : Even (gSum (2 ^ a) * gSum (m ^ 2)) :=
    (even_gSum_sq_of_odd_squarefree_gt_one hm_gt hm_odd hm_sq).mul_left _
  have hs_odd : Odd (sig (2 ^ a) * sig (m ^ 2)) :=
    (odd_sig_two_pow a).mul (odd_sig_sq_of_odd_squarefree hm_odd hm_sq)
  have hrhs_odd : Odd (gSum (2 ^ a) * gSum (m ^ 2) + sig (2 ^ a) * sig (m ^ 2)) :=
    hg_even.add_odd hs_odd
  rw [← heq] at hrhs_odd
  exact (Nat.not_even_iff_odd.mpr hrhs_odd) hlhs

/-- **Theorem A(5):** For any even solution `2 ^ a * m` (`a ≥ 1`, `m` odd),
`2 ^ (a + 1) ∣ (gSum m - sig m)` in `ℤ`. -/
theorem even_solution_two_pow_dvd_g_sub_sigma {a m : ℕ} (_ha : 1 ≤ a) (hm_odd : Odd m)
    (hsol : IsA245212Solution (2 ^ a * m)) :
    ((2 : ℤ) ^ (a + 1)) ∣ (gSum m : ℤ) - (sig m : ℤ) := by
  rw [isA245212Solution_iff_defs] at hsol
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2m
      obtain ⟨k, hk⟩ := h2m
      obtain ⟨t, ht⟩ := hm_odd
      omega)).pow_left a
  have heq := hsol.2
  rw [tau_mul_of_coprime hcop, gSum_mul_of_coprime hcop, sig_mul_of_coprime hcop,
      tau_prime_pow Nat.prime_two a, gSum_two_pow a] at heq
  have hs2 := sig_two_pow a
  zify at heq hs2
  have hsig2 : (sig (2 ^ a) : ℤ) = (2 : ℤ) ^ (a + 1) - 1 := by linarith
  have hpow : 2 * (2 : ℤ) ^ a = (2 : ℤ) ^ (a + 1) := by ring
  refine ⟨((a : ℤ) + 1) * (m : ℤ) * (tau m : ℤ) - (a : ℤ) * (gSum m : ℤ) - (sig m : ℤ), ?_⟩
  rw [hsig2] at heq
  linear_combination -heq + ((a : ℤ) + 1) * (m : ℤ) * (tau m : ℤ) * hpow

/-! ## Section 4: Theorem B ($\omega_{\mathrm{odd}}(n) = 1$) -/

lemma sig_prime_pow_lt_mul {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    sig (p ^ e) < (e + 1) * p ^ e := by
  rw [sig_prime_pow hp]
  have hlt0 : p ^ 0 < p ^ e := by
    rw [pow_zero]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hle : ∀ j ∈ Finset.range (e + 1), p ^ j ≤ p ^ e := by
    intro j hj
    exact Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h0mem : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
  have hsum_lt : ∑ j ∈ Finset.range (e + 1), p ^ j < ∑ _j ∈ Finset.range (e + 1), p ^ e :=
    Finset.sum_lt_sum hle ⟨0, h0mem, hlt0⟩
  simpa using hsum_lt

lemma succ_lt_two_pow_succ_sub_one {a : ℕ} (ha : 2 ≤ a) : a + 1 < 2 ^ (a + 1) - 1 := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- **Theorem B:** No integer of the form `2 ^ a * p ^ e` with `p` an odd prime and `e ≥ 1`
is a solution to OEIS A245212. -/
theorem no_solution_two_pow_mul_odd_prime_pow (a : ℕ) {p e : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (he : 1 ≤ e) :
    ¬ IsA245212Solution (2 ^ a * p ^ e) := by
  intro hsol
  rw [isA245212Solution_iff_defs] at hsol
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd 2) hp_odd
  have hcop : Nat.Coprime (2 ^ a) (p ^ e) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp_ne2)).pow a e
  have heq := hsol.2
  rw [tau_mul_of_coprime hcop, gSum_mul_of_coprime hcop, sig_mul_of_coprime hcop,
      tau_prime_pow Nat.prime_two a, tau_prime_pow hp e] at heq
  have hg2 := gSum_two_pow a
  have hs2 := sig_two_pow a
  have hgp := gSum_prime_pow_int hp e
  have hlt := sig_prime_pow_lt_mul hp he
  zify at heq hg2 hs2 hlt
  have h2sum : (gSum (2 ^ a) : ℤ) + (sig (2 ^ a) : ℤ) = ((a : ℤ) + 1) * (2 : ℤ) ^ (a + 1) := by
    linarith
  have hfac :
      ((sig (2 ^ a) : ℤ) * ((p : ℤ) - 1) - (gSum (2 ^ a) : ℤ)) *
        (((e : ℤ) + 1) * (p : ℤ) ^ e - (sig (p ^ e) : ℤ)) = 0 := by
    have h1 : ((p : ℤ) - 1) * (2 * ((2 : ℤ) ^ a * (p : ℤ) ^ e) * (((a : ℤ) + 1) * ((e : ℤ) + 1))) =
        ((p : ℤ) - 1) * ((gSum (2 ^ a) : ℤ) * (gSum (p ^ e) : ℤ) + (sig (2 ^ a) : ℤ) * (sig (p ^ e) : ℤ)) :=
      congrArg (fun x => ((p : ℤ) - 1) * x) heq
    have h2pow : 2 * (2 : ℤ) ^ a = (2 : ℤ) ^ (a + 1) := by ring
    have hppow : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by ring
    calc
      ((sig (2 ^ a) : ℤ) * ((p : ℤ) - 1) - (gSum (2 ^ a) : ℤ)) *
          (((e : ℤ) + 1) * (p : ℤ) ^ e - (sig (p ^ e) : ℤ))
          = ((p : ℤ) - 1) * (((gSum (2 ^ a) : ℤ) + (sig (2 ^ a) : ℤ)) * ((e : ℤ) + 1) * (p : ℤ) ^ e)
            - (gSum (2 ^ a) : ℤ) * (((e : ℤ) + 1) * ((p : ℤ) * (p : ℤ) ^ e) - (sig (p ^ e) : ℤ))
            - ((p : ℤ) - 1) * (sig (2 ^ a) : ℤ) * (sig (p ^ e) : ℤ) := by ring
      _ = ((p : ℤ) - 1) * ((((a : ℤ) + 1) * (2 : ℤ) ^ (a + 1)) * ((e : ℤ) + 1) * (p : ℤ) ^ e)
            - (gSum (2 ^ a) : ℤ) * (((e : ℤ) + 1) * (p : ℤ) ^ (e + 1) - (sig (p ^ e) : ℤ))
            - ((p : ℤ) - 1) * (sig (2 ^ a) : ℤ) * (sig (p ^ e) : ℤ) := by rw [h2sum, ← hppow]
      _ = ((p : ℤ) - 1) * (2 * ((2 : ℤ) ^ a * (p : ℤ) ^ e) * (((a : ℤ) + 1) * ((e : ℤ) + 1)))
            - (gSum (2 ^ a) : ℤ) * (((p : ℤ) - 1) * (gSum (p ^ e) : ℤ))
            - ((p : ℤ) - 1) * (sig (2 ^ a) : ℤ) * (sig (p ^ e) : ℤ) := by rw [← h2pow, ← hgp]; ring
      _ = 0 := by rw [h1]; ring
  have hT_pos : (0 : ℤ) < ((e : ℤ) + 1) * (p : ℤ) ^ e - (sig (p ^ e) : ℤ) := by linarith
  have hzero : (sig (2 ^ a) : ℤ) * ((p : ℤ) - 1) - (gSum (2 ^ a) : ℤ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hT_pos)
  have hrel : ((2 : ℤ) ^ (a + 1) - 1) * ((p : ℤ) - 1 - (a : ℤ)) = (a : ℤ) + 1 := by
    nlinarith
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · interval_cases a
    · have : (p : ℤ) = 2 := by norm_num at hrel; linarith
      exact hp_ne2 (by exact_mod_cast this)
    · norm_num at hrel
      omega
  · have hbig : (a : ℤ) + 1 < (2 : ℤ) ^ (a + 1) - 1 := by
      have h := succ_lt_two_pow_succ_sub_one ha2
      have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
      zify [h1] at h
      exact h
    have hq_pos : (0 : ℤ) < (p : ℤ) - 1 - (a : ℤ) := by
      nlinarith
    have hq_ge1 : (1 : ℤ) ≤ (p : ℤ) - 1 - (a : ℤ) := by omega
    nlinarith

/-! ## Section 5: Theorem C ($\omega(n) \le 2$) -/

/-- Exact prime-power upper bound on $\sigma(p^e)$:
$2 p \sigma(p^e) \le (p + 1)(e + 1) p^e$ for all primes $p$ and $e \ge 1$. -/
lemma two_mul_p_mul_sig_prime_pow_le {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    2 * p * sig (p ^ e) ≤ (p + 1) * (e + 1) * p ^ e := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one, sig_prime p hp]
    linarith
  | succ k hk ih =>
    rw [sig_prime_pow_succ hp]
    have hmul : 2 * p * (sig (p ^ k) + p ^ (k + 1)) = 2 * p * sig (p ^ k) + 2 * p ^ (k + 2) := by
      ring
    rw [hmul]
    have hstep : (p + 1) * (k + 1) * p ^ k + 2 * p ^ (k + 2) ≤ (p + 1) * (k + 2) * p ^ (k + 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      zify
      have hdiff :
          ((p : ℤ) + 1) * ((k : ℤ) + 2) * (p : ℤ) ^ (k + 1) -
            (((p : ℤ) + 1) * ((k : ℤ) + 1) * (p : ℤ) ^ k + 2 * (p : ℤ) ^ (k + 2))
          = (p : ℤ) ^ k * ((k : ℤ) * ((p : ℤ) ^ 2 - 1) + ((p : ℤ) - 1)) := by ring
      have hp1Z : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      have hp2Z : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      have hnn : (0 : ℤ) ≤ (p : ℤ) ^ k * ((k : ℤ) * ((p : ℤ) ^ 2 - 1) + ((p : ℤ) - 1)) := by
        positivity
      linarith
    exact le_trans (Nat.add_le_add_right ih _) hstep

lemma no_solution_two_odd_prime_pows {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ IsA245212Solution (p ^ a * q ^ b) := by
  intro hsol
  rw [isA245212Solution_iff_defs] at hsol
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)).pow a b
  have hq5 : 5 ≤ q := by
    by_contra hlt
    have hq4 : q = 4 := by omega
    subst hq4
    exact (by decide : ¬ Nat.Prime 4) hq
  have heq := hsol.2
  rw [tau_mul_of_coprime hcop, gSum_mul_of_coprime hcop, sig_mul_of_coprime hcop,
      tau_prime_pow hp a, tau_prime_pow hq b] at heq
  set D1 : ℚ := (a + 1 : ℚ) * (p : ℚ) ^ a
  set D2 : ℚ := (b + 1 : ℚ) * (q : ℚ) ^ b
  have hD1_pos : (0 : ℚ) < D1 := by positivity
  have hD2_pos : (0 : ℚ) < D2 := by positivity
  set B1 : ℚ := (sig (p ^ a) : ℚ) / D1
  set B2 : ℚ := (sig (q ^ b) : ℚ) / D2
  set A1 : ℚ := (gSum (p ^ a) : ℚ) / D1
  set A2 : ℚ := (gSum (q ^ b) : ℚ) / D2
  set t1 : ℚ := 1 - B1
  set t2 : ℚ := 1 - B2
  have hAB : A1 * A2 + B1 * B2 = 2 := by
    have heqQ : (2 : ℚ) * (D1 * D2) = (gSum (p ^ a) : ℚ) * (gSum (q ^ b) : ℚ) +
        (sig (p ^ a) : ℚ) * (sig (q ^ b) : ℚ) := by
      have : (2 * (p ^ a * q ^ b) * ((a + 1) * (b + 1)) : ℚ) =
          (gSum (p ^ a) * gSum (q ^ b) + sig (p ^ a) * sig (q ^ b) : ℚ) := by
        exact_mod_cast heq
      dsimp only [D1, D2]
      linarith
    dsimp only [A1, A2, B1, B2]
    field_simp [ne_of_gt hD1_pos, ne_of_gt hD2_pos]
    linarith
  have hA1_eq : A1 = 1 + t1 / ((p : ℚ) - 1) := by
    have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      linarith
    have hg := gSum_prime_pow_int hp a
    have hgQ : ((p : ℚ) - 1) * (gSum (p ^ a) : ℚ) = ((a : ℚ) + 1) * (p : ℚ) ^ (a + 1) - (sig (p ^ a) : ℚ) := by
      exact_mod_cast hg
    dsimp only [A1, t1, B1, D1]
    field_simp [ne_of_gt hp_sub, ne_of_gt hD1_pos]
    rw [pow_succ] at hgQ
    linarith
  have hA2_eq : A2 = 1 + t2 / ((q : ℚ) - 1) := by
    have hq_sub : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hq5
      linarith
    have hg := gSum_prime_pow_int hq b
    have hgQ : ((q : ℚ) - 1) * (gSum (q ^ b) : ℚ) = ((b : ℚ) + 1) * (q : ℚ) ^ (b + 1) - (sig (q ^ b) : ℚ) := by
      exact_mod_cast hg
    dsimp only [A2, t2, B2, D2]
    field_simp [ne_of_gt hq_sub, ne_of_gt hD2_pos]
    rw [pow_succ] at hgQ
    linarith
  have hB1_pos : (0 : ℚ) < B1 := by
    have hs : (1 : ℚ) ≤ sig (p ^ a) := by
      exact_mod_cast sig_pos_of_pos (Nat.one_le_pow _ _ hp.pos)
    exact div_pos (by linarith) hD1_pos
  have hB2_pos : (0 : ℚ) < B2 := by
    have hs : (1 : ℚ) ≤ sig (q ^ b) := by
      exact_mod_cast sig_pos_of_pos (Nat.one_le_pow _ _ hq.pos)
    exact div_pos (by linarith) hD2_pos
  have hB1_le : B1 ≤ 2 / 3 := by
    have hle := two_mul_p_mul_sig_prime_pow_le hp ha
    have hleQ : 2 * (p : ℚ) * (sig (p ^ a) : ℚ) ≤ ((p : ℚ) + 1) * ((a : ℚ) + 1) * (p : ℚ) ^ a := by
      exact_mod_cast hle
    have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    dsimp only [B1]
    rw [div_le_iff₀ hD1_pos]
    have hD1_eq : ((p : ℚ) + 1) * D1 = ((p : ℚ) + 1) * ((a : ℚ) + 1) * (p : ℚ) ^ a := by
      dsimp only [D1]; ring
    nlinarith
  have hB2_le : B2 ≤ 3 / 5 := by
    have hle := two_mul_p_mul_sig_prime_pow_le hq hb
    have hleQ : 2 * (q : ℚ) * (sig (q ^ b) : ℚ) ≤ ((q : ℚ) + 1) * ((b : ℚ) + 1) * (q : ℚ) ^ b := by
      exact_mod_cast hle
    have hqQ : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    dsimp only [B2]
    rw [div_le_iff₀ hD2_pos]
    have hD2_eq : ((q : ℚ) + 1) * D2 = ((q : ℚ) + 1) * ((b : ℚ) + 1) * (q : ℚ) ^ b := by
      dsimp only [D2]; ring
    nlinarith
  have ht1_lo : (1 / 3 : ℚ) ≤ t1 := by dsimp only [t1]; linarith
  have ht1_hi : t1 ≤ 1 := by dsimp only [t1]; linarith
  have ht2_lo : (2 / 5 : ℚ) ≤ t2 := by dsimp only [t2]; linarith
  have ht2_hi : t2 ≤ 1 := by dsimp only [t2]; linarith
  have hA1_le : A1 ≤ 1 + t1 / 2 := by
    rw [hA1_eq]
    have hpQ : (2 : ℚ) ≤ (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      linarith
    have hdiv : t1 / ((p : ℚ) - 1) ≤ t1 / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hpQ
    linarith
  have hA2_le : A2 ≤ 1 + t2 / 4 := by
    rw [hA2_eq]
    have hqQ : (4 : ℚ) ≤ (q : ℚ) - 1 := by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hq5
      linarith
    have hdiv : t2 / ((q : ℚ) - 1) ≤ t2 / 4 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hqQ
    linarith
  have hA1_nonneg : (0 : ℚ) ≤ A1 := div_nonneg (Nat.cast_nonneg _) (le_of_lt hD1_pos)
  have hA2_nonneg : (0 : ℚ) ≤ A2 := div_nonneg (Nat.cast_nonneg _) (le_of_lt hD2_pos)
  have hprod_le : A1 * A2 ≤ (1 + t1 / 2) * (1 + t2 / 4) :=
    mul_le_mul hA1_le hA2_le hA2_nonneg (by linarith)
  have hB_eq : B1 * B2 = (1 - t1) * (1 - t2) := by
    dsimp only [t1, t2]; ring
  nlinarith

/-- **Theorem C:** No non-power-of-two integer `n ≥ 1` with `ω(n) = n.primeFactors.card ≤ 2`
is a solution to OEIS A245212 (covering BOTH even and odd `n`). -/
theorem no_solution_omega_le_two {n : ℕ} (hn : 1 ≤ n)
    (hcard : n.primeFactors.card ≤ 2) (hnot2 : ¬ ∃ k : ℕ, n = 2 ^ k) :
    ¬ IsA245212Solution n := by
  have hn0 : n ≠ 0 := by omega
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcases with hc0 | hc1 | hc2
  · rw [Finset.card_eq_zero] at hc0
    rw [hc0, Finset.prod_empty] at hprod
    exact False.elim (hnot2 ⟨0, hprod.symm⟩)
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have he_pos : 1 ≤ n.factorization p := by
      have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp_mem
      omega
    rw [hp_eq, Finset.prod_singleton] at hprod
    rw [← hprod]
    by_cases hp2 : p = 2
    · subst hp2
      exact False.elim (hnot2 ⟨n.factorization 2, hprod.symm⟩)
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      simpa using no_solution_two_pow_mul_odd_prime_pow 0 hp hp_odd he_pos
  · obtain ⟨p, q, hpq_ne, hpq_eq⟩ := Finset.card_eq_two.mp hc2
    wlog hpq : p < q generalizing p q
    · have hqp : q < p := lt_of_le_of_ne (not_lt.mp hpq) (Ne.symm hpq_ne)
      exact this q p (Ne.symm hpq_ne) (by rw [Finset.pair_comm]; exact hpq_eq) hqp
    have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; simp
    have hq_mem : q ∈ n.primeFactors := by rw [hpq_eq]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have ha : 1 ≤ n.factorization p := by
      have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp_mem
      omega
    have hb : 1 ≤ n.factorization q := by
      have : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq_mem
      omega
    rw [hpq_eq, Finset.prod_pair (ne_of_lt hpq)] at hprod
    rw [← hprod]
    by_cases hp2 : p = 2
    · subst hp2
      have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
      exact no_solution_two_pow_mul_odd_prime_pow (n.factorization 2) hq hq_odd hb
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      exact no_solution_two_odd_prime_pows hp hq hp3 hpq ha hb

/-! ## Section 6: Theorem D ($v_2(n) \le 2 q - 1$) -/

/-- Exact prime-power lower bound on $g(q^e)$:
$2 q \cdot g(q^e) \ge (2 q + 1)(e + 1) q^e$ for all primes $q$ and $e \ge 1$. -/
lemma two_mul_q_mul_gSum_prime_pow_ge {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    (2 * q + 1) * (e + 1) * q ^ e ≤ 2 * q * gSum (q ^ e) := by
  have hsig := two_mul_p_mul_sig_prime_pow_le hq he
  have hg := gSum_prime_pow_mul_pred hq e
  have hq1 : 1 ≤ q := hq.one_le
  have hq2 : 2 ≤ q := hq.two_le
  zify [hq1] at hsig hg ⊢
  have hg2 : 2 * (q : ℤ) * (((q : ℤ) - 1) * (gSum (q ^ e) : ℤ) + (sig (q ^ e) : ℤ)) =
      2 * (q : ℤ) * (((e : ℤ) + 1) * (q : ℤ) ^ (e + 1)) :=
    congrArg (2 * (q : ℤ) * ·) hg
  have hpow : (q : ℤ) ^ (e + 1) = (q : ℤ) * (q : ℤ) ^ e := by ring
  have hstep : ((q : ℤ) - 1) * ((2 * (q : ℤ) + 1) * ((e : ℤ) + 1) * (q : ℤ) ^ e) ≤
      ((q : ℤ) - 1) * (2 * (q : ℤ) * (gSum (q ^ e) : ℤ)) := by
    have h1 : ((q : ℤ) - 1) * (2 * (q : ℤ) * (gSum (q ^ e) : ℤ)) =
        2 * (q : ℤ) * ((e : ℤ) + 1) * (q : ℤ) * (q : ℤ) ^ e - 2 * (q : ℤ) * (sig (q ^ e) : ℤ) := by
      rw [hpow] at hg2; linarith
    have h2 : ((q : ℤ) - 1) * ((2 * (q : ℤ) + 1) * ((e : ℤ) + 1) * (q : ℤ) ^ e) =
        2 * (q : ℤ) * ((e : ℤ) + 1) * (q : ℤ) * (q : ℤ) ^ e - ((q : ℤ) + 1) * ((e : ℤ) + 1) * (q : ℤ) ^ e := by
      ring
    linarith
  have hq_sub_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  nlinarith

/-- **Theorem D (Tight $v_2(n)$ upper bound from smallest odd prime):**
If `2 ^ a * m` is a solution with `1 ≤ a`, `Odd m`, and odd prime `q ∣ m`, then `a ≤ 2 * q - 1`. -/
theorem v2_le_two_mul_odd_prime_sub_one {a m q : ℕ}
    (_ha : 1 ≤ a) (hm_odd : Odd m) (hq : q.Prime) (_hq_odd : Odd q) (hqm : q ∣ m)
    (hsol : IsA245212Solution (2 ^ a * m)) :
    a ≤ 2 * q - 1 := by
  by_contra hgt
  have ha_ge : 2 * q ≤ a := by omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (by simp : ¬ Odd 0) hm_odd
  set e : ℕ := m.factorization q
  have he_pos : 1 ≤ e := by
    have : 0 < m.factorization q := Nat.Prime.factorization_pos_of_dvd hq hm0 hqm
    omega
  have hqe_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
  obtain ⟨k, hk_eq⟩ := hqe_dvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk_eq
    exact hm0 hk_eq
  have hcop_qk : Nat.Coprime (q ^ e) k := by
    refine (hq.coprime_iff_not_dvd.mpr ?_).pow_left e
    intro hqk
    have hpow_dvd : q ^ (e + 1) ∣ m := by
      rw [hk_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ e) hqk
    have hle := (hq.pow_dvd_iff_le_factorization hm0).mp hpow_dvd
    omega
  have hcop_2m : Nat.Coprime (2 ^ a) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2m
      obtain ⟨t1, ht1⟩ := h2m
      obtain ⟨t2, ht2⟩ := hm_odd
      omega)).pow_left a
  rw [isA245212Solution_iff_defs] at hsol
  have heq := hsol.2
  rw [tau_mul_of_coprime hcop_2m, gSum_mul_of_coprime hcop_2m,
      hk_eq, tau_mul_of_coprime hcop_qk, gSum_mul_of_coprime hcop_qk,
      tau_prime_pow Nat.prime_two a, tau_prime_pow hq e] at heq
  have h1 : 4 * q * (a + 1) * 2 ^ a < (2 * q + 1) * gSum (2 ^ a) := by
    rw [gSum_two_pow a]
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    rw [hpow]
    have hmul_le : (4 * q * a + 4 * q) * 2 ^ a ≤ (4 * q * a + 2 * a) * 2 ^ a :=
      Nat.mul_le_mul_right (2 ^ a) (by omega)
    calc
      4 * q * (a + 1) * 2 ^ a = (4 * q * a + 4 * q) * 2 ^ a := by ring
      _ ≤ (4 * q * a + 2 * a) * 2 ^ a := hmul_le
      _ < (4 * q * a + 2 * a) * 2 ^ a + (2 * q + 1) := by omega
      _ = (2 * q + 1) * (a * (2 * 2 ^ a) + 1) := by ring
  have h2 : (2 * q + 1) * (e + 1) * q ^ e ≤ 2 * q * gSum (q ^ e) :=
    two_mul_q_mul_gSum_prime_pow_ge hq he_pos
  have h3 : k * tau k ≤ gSum k := n_mul_tau_le_gSum (Nat.pos_of_ne_zero hk0)
  have hprod_gt :
      2 * q * (2 * q + 1) * (2 * (2 ^ a * (q ^ e * k)) * ((a + 1) * ((e + 1) * tau k))) <
        2 * q * (2 * q + 1) * (gSum (2 ^ a) * (gSum (q ^ e) * gSum k)) := by
    have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
    have hpos2 : 0 < (2 * q + 1) * (e + 1) * q ^ e := by positivity
    have hpos3 : 0 < k * tau k := by
      have htk : 1 ≤ tau k := by
        have h1mem : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk0
        exact Finset.card_pos.mpr ⟨1, h1mem⟩
      exact Nat.mul_pos (Nat.pos_of_ne_zero hk0) htk
    have h12 :
        (4 * q * (a + 1) * 2 ^ a) * ((2 * q + 1) * (e + 1) * q ^ e) <
          ((2 * q + 1) * gSum (2 ^ a)) * (2 * q * gSum (q ^ e)) :=
      Nat.mul_lt_mul_of_lt_of_le h1 h2 (lt_of_lt_of_le hpos2 h2)
    have h123 :
        (4 * q * (a + 1) * 2 ^ a) * ((2 * q + 1) * (e + 1) * q ^ e) * (k * tau k) <
          ((2 * q + 1) * gSum (2 ^ a)) * (2 * q * gSum (q ^ e)) * gSum k :=
      Nat.mul_lt_mul_of_lt_of_le h12 h3 (lt_of_lt_of_le hpos3 h3)
    calc
      2 * q * (2 * q + 1) * (2 * (2 ^ a * (q ^ e * k)) * ((a + 1) * ((e + 1) * tau k)))
          = (4 * q * (a + 1) * 2 ^ a) * ((2 * q + 1) * (e + 1) * q ^ e) * (k * tau k) := by ring
      _ < ((2 * q + 1) * gSum (2 ^ a)) * (2 * q * gSum (q ^ e)) * gSum k := h123
      _ = 2 * q * (2 * q + 1) * (gSum (2 ^ a) * (gSum (q ^ e) * gSum k)) := by ring
  have hg_gt : 2 * (2 ^ a * (q ^ e * k)) * ((a + 1) * ((e + 1) * tau k)) <
      gSum (2 ^ a) * (gSum (q ^ e) * gSum k) :=
    Nat.lt_of_mul_lt_mul_left hprod_gt
  omega

/-! ## Section 7: Theorem E (Exact Prime-Power Divisibility & Non-Vanishing) -/

/-- **Theorem E (Exact algebraic divisibility):**
For every solution `n = M * p ^ e` with `Nat.Coprime M p` and `p.Prime`:
`(p : ℤ) ^ e ∣ (gSum M : ℤ) - (sig M : ℤ) * ((p : ℤ) - 1)`. -/
theorem prime_pow_dvd_g_sub_sigma {M p e : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime M p)
    (hsol : IsA245212Solution (M * p ^ e)) :
    ((p : ℤ) ^ e) ∣ (gSum M : ℤ) - (sig M : ℤ) * ((p : ℤ) - 1) := by
  rw [isA245212Solution_iff_defs] at hsol
  have hcop_e : Nat.Coprime M (p ^ e) := hcop.pow_right e
  have heq := hsol.2
  rw [tau_mul_of_coprime hcop_e, gSum_mul_of_coprime hcop_e, sig_mul_of_coprime hcop_e,
      tau_prime_pow hp e] at heq
  have hgsq := gSum_prime_pow_mul_sq_int hp e
  have hsp := sig_prime_pow_int hp e
  zify at heq
  refine ⟨2 * (M : ℤ) * (tau M : ℤ) * ((e : ℤ) + 1) * ((p : ℤ) - 1) ^ 2
      - (gSum M : ℤ) * (((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * (p : ℤ)
      - (sig M : ℤ) * ((p : ℤ) - 1) * (p : ℤ), ?_⟩
  have hmul : ((p : ℤ) - 1) ^ 2 * (2 * ((M : ℤ) * (p : ℤ) ^ e) * ((tau M : ℤ) * ((e : ℤ) + 1))) =
      ((p : ℤ) - 1) ^ 2 * ((gSum M : ℤ) * (gSum (p ^ e) : ℤ) + (sig M : ℤ) * (sig (p ^ e) : ℤ)) :=
    congrArg (fun x => ((p : ℤ) - 1) ^ 2 * x) heq
  have hppow : (p : ℤ) ^ (e + 1) = (p : ℤ) ^ e * (p : ℤ) := by ring
  have hrewrite :
      ((p : ℤ) - 1) ^ 2 * ((gSum M : ℤ) * (gSum (p ^ e) : ℤ) + (sig M : ℤ) * (sig (p ^ e) : ℤ)) =
        (gSum M : ℤ) * ((((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * ((p : ℤ) ^ e * (p : ℤ)) + 1)
          + (sig M : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) ^ e * (p : ℤ) - 1) := by
    calc
      ((p : ℤ) - 1) ^ 2 * ((gSum M : ℤ) * (gSum (p ^ e) : ℤ) + (sig M : ℤ) * (sig (p ^ e) : ℤ))
          = (gSum M : ℤ) * (((p : ℤ) - 1) ^ 2 * (gSum (p ^ e) : ℤ))
            + (sig M : ℤ) * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (sig (p ^ e) : ℤ)) := by ring
      _ = (gSum M : ℤ) * ((((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * (p : ℤ) ^ (e + 1) + 1)
            + (sig M : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) ^ (e + 1) - 1) := by rw [hgsq, hsp]
      _ = (gSum M : ℤ) * ((((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * ((p : ℤ) ^ e * (p : ℤ)) + 1)
            + (sig M : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) ^ e * (p : ℤ) - 1) := by rw [hppow]
  have hcomb := hmul.trans hrewrite
  linear_combination -hcomb

/-- **Theorem E (Non-vanishing & solution inheritance):**
If `M * p ^ e` is a solution (`Nat.Coprime M p`, `p.Prime`) and `M` is NOT itself a solution,
then `(gSum M : ℤ) - (sig M : ℤ) * ((p : ℤ) - 1) ≠ 0`. -/
theorem prime_pow_g_sub_sigma_ne_zero {M p e : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime M p)
    (hsol : IsA245212Solution (M * p ^ e)) (hM_not : ¬ IsA245212Solution M) :
    (gSum M : ℤ) - (sig M : ℤ) * ((p : ℤ) - 1) ≠ 0 := by
  intro hzero
  apply hM_not
  rw [isA245212Solution_iff_defs] at hsol ⊢
  have hM1 : 1 ≤ M := by
    by_contra hM0
    have : M = 0 := by omega
    subst this
    simp at hsol
  refine ⟨hM1, ?_⟩
  have hcop_e : Nat.Coprime M (p ^ e) := hcop.pow_right e
  have heq := hsol.2
  rw [tau_mul_of_coprime hcop_e, gSum_mul_of_coprime hcop_e, sig_mul_of_coprime hcop_e,
      tau_prime_pow hp e] at heq
  have hgsq := gSum_prime_pow_mul_sq_int hp e
  have hsp := sig_prime_pow_int hp e
  zify at heq ⊢
  have hmul : ((p : ℤ) - 1) ^ 2 * (2 * ((M : ℤ) * (p : ℤ) ^ e) * ((tau M : ℤ) * ((e : ℤ) + 1))) =
      ((p : ℤ) - 1) ^ 2 * ((gSum M : ℤ) * (gSum (p ^ e) : ℤ) + (sig M : ℤ) * (sig (p ^ e) : ℤ)) :=
    congrArg (fun x => ((p : ℤ) - 1) ^ 2 * x) heq
  have hppow : (p : ℤ) ^ (e + 1) = (p : ℤ) ^ e * (p : ℤ) := by ring
  have hgM : (gSum M : ℤ) = (sig M : ℤ) * ((p : ℤ) - 1) := by linarith
  have hfac :
      ((p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1)) *
        (2 * (M : ℤ) * (tau M : ℤ) - ((gSum M : ℤ) + (sig M : ℤ))) = 0 := by
    calc
      ((p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1)) *
          (2 * (M : ℤ) * (tau M : ℤ) - ((gSum M : ℤ) + (sig M : ℤ)))
          = ((p : ℤ) - 1) ^ 2 * (2 * ((M : ℤ) * (p : ℤ) ^ e) * ((tau M : ℤ) * ((e : ℤ) + 1)))
            - (p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1) * ((gSum M : ℤ) + (sig M : ℤ)) := by ring
      _ = ((p : ℤ) - 1) ^ 2 * ((gSum M : ℤ) * (gSum (p ^ e) : ℤ) + (sig M : ℤ) * (sig (p ^ e) : ℤ))
            - (p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1) * ((gSum M : ℤ) + (sig M : ℤ)) := by rw [hmul]
      _ = (gSum M : ℤ) * (((p : ℤ) - 1) ^ 2 * (gSum (p ^ e) : ℤ))
            + (sig M : ℤ) * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (sig (p ^ e) : ℤ))
            - (p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1) * ((gSum M : ℤ) + (sig M : ℤ)) := by ring
      _ = (gSum M : ℤ) * ((((e : ℤ) + 1) * ((p : ℤ) - 1) - 1) * (p : ℤ) ^ (e + 1) + 1)
            + (sig M : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) ^ (e + 1) - 1)
            - (p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1) * ((gSum M : ℤ) + (sig M : ℤ)) := by rw [hgsq, hsp]
      _ = 0 := by rw [hgM, hppow]; ring
  have hpos_coeff : (0 : ℤ) < (p : ℤ) ^ e * ((p : ℤ) - 1) ^ 2 * ((e : ℤ) + 1) := by
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hpe : (0 : ℤ) < (p : ℤ) ^ e := by positivity
    have hpm1 : (0 : ℤ) < ((p : ℤ) - 1) ^ 2 := by nlinarith
    have he1 : (0 : ℤ) < (e : ℤ) + 1 := by positivity
    positivity
  have hdiff : 2 * (M : ℤ) * (tau M : ℤ) - ((gSum M : ℤ) + (sig M : ℤ)) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos_coeff)
  linarith

end OEISA245212
