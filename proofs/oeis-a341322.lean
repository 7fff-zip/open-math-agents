import OMAStatements.S_oeis_a341322
import Mathlib

open OMA.S_oeis_a341322

theorem intlem (p q g m : ℤ) (hp : 0 < p) (hg : 0 < g) (hpq : p < q) (hqr : q < p + g)
    (h : g ^ 2 + 4 * q = (2 * p + g) * m) : 2 * p < g ^ 2 + g := by
  by_contra hc
  push_neg at hc
  have hm1 : 1 ≤ m := by
    by_contra hm; push_neg at hm
    have : (2 * p + g) * m ≤ 0 := by nlinarith
    nlinarith
  rcases lt_or_ge m 4 with hm4 | hm4
  · interval_cases m
    · nlinarith
    · have : g < 2 := by nlinarith
      have : g = 1 := by omega
      subst this; omega
    · nlinarith
  · nlinarith

theorem natlem (p q r : ℕ) (hpq : p < q) (hqr : q < r) (hp : 0 < p)
    (h : (p * r) % (p + r) = q) : 2 * p < (r - p) ^ 2 + (r - p) := by
  have hd := Nat.div_add_mod (p * r) (p + r)
  rw [h] at hd
  set j := (p * r) / (p + r)
  obtain ⟨g, rfl⟩ : ∃ g, r = p + g := ⟨r - p, by omega⟩
  rw [show p + g - p = g by omega]
  have key := intlem p q g ((2 * p + g : ℕ) - 4 * j : ℤ) (by exact_mod_cast hp) (by omega)
    (by exact_mod_cast hpq) (by exact_mod_cast hqr) (by
      have : ((p + (p + g)) * j + q : ℤ) = p * (p + g) := by exact_mod_cast hd
      push_cast
      nlinarith)
  exact_mod_cast key

theorem OMA.solution : type_of% @OMA.S_oeis_a341322.main := by
  rintro ⟨C, hC⟩
  set D := max C 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hCD : ∀ k : ℕ, ((P (k + 1) : ℝ) - P k) ≤ D * (Real.log (P k)) ^ 2 := fun k =>
    (hC k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  set K := 25 * D ^ 2 + 5 * D with hK
  have hK0 : 0 < K := by positivity
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ 4 / (1 * x + 0) < 2 / K :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOf_prime
  apply (Set.finite_Iio (⌈max X0 3⌉₊)).subset
  rintro _ ⟨k, rfl, hk⟩
  simp only [Set.mem_Iio]
  by_contra hlt
  push_neg at hlt
  set x : ℝ := (P k : ℝ) with hx
  have hx3 : max X0 3 ≤ x := Nat.ceil_le.mp hlt
  have hxX : X0 ≤ x := (le_max_left _ _).trans hx3
  have hx3' : 3 ≤ x := (le_max_right _ _).trans hx3
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9; linarith
  set L := Real.log x with hLdef
  have hsmall : L ^ 4 / x < 2 / K := by simpa using hX0 x hxX
  have hL4 : K * L ^ 4 < 2 * x := by
    rw [div_lt_div_iff₀ hx0 hK0] at hsmall; linarith
  have hL21 : 1 ≤ L ^ 2 := by nlinarith
  have hL24 : L ^ 2 ≤ L ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hL21 (sq_nonneg L)]
  have hpq := hmono (show k < k + 1 by omega)
  have hqr := hmono (show k + 1 < k + 2 by omega)
  have hp0 : 0 < P k := (Nat.prime_nth_prime k).pos
  have g1 := hCD k
  have g2 := hCD (k + 1)
  rw [← hx, ← hLdef] at g1
  set y : ℝ := (P (k + 1) : ℝ) with hy
  have hy0 : 0 < y := by
    have : (0 : ℝ) < P (k + 1) := by exact_mod_cast (Nat.prime_nth_prime (k + 1)).pos
    exact this
  have hyx : y ≤ x ^ 2 := by nlinarith
  have hlogy : Real.log y ≤ 2 * L := by
    have := Real.log_le_log hy0 hyx
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by
    have : (1 : ℝ) ≤ P (k + 1) := by exact_mod_cast (Nat.prime_nth_prime (k + 1)).one_lt.le
    exact this)
  have hgap : ((P (k + 2) : ℝ) - P k) ≤ 5 * D * L ^ 2 := by
    have : Real.log y ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have g2' : ((P (k + 2) : ℝ) - y) ≤ D * Real.log y ^ 2 := g2
    nlinarith
  have hn := natlem _ _ _ hpq hqr hp0 hk
  have hgR : ((P (k + 2) - P k : ℕ) : ℝ) = (P (k + 2) : ℝ) - P k := by
    rw [Nat.cast_sub (hpq.trans hqr).le]
  have hnR : (2 * x : ℝ) < ((P (k + 2) : ℝ) - P k) ^ 2 + ((P (k + 2) : ℝ) - P k) := by
    rw [← hgR]; rw [hx]; exact_mod_cast hn
  have hg0 : (0 : ℝ) ≤ (P (k + 2) : ℝ) - P k := by rw [← hgR]; positivity
  have : ((P (k + 2) : ℝ) - P k) ^ 2 + ((P (k + 2) : ℝ) - P k) ≤ K * L ^ 4 := by
    have h1 : ((P (k + 2) : ℝ) - P k) ^ 2 ≤ (5 * D * L ^ 2) ^ 2 := by
      exact pow_le_pow_left₀ hg0 hgap 2
    rw [hK]
    nlinarith
  linarith
