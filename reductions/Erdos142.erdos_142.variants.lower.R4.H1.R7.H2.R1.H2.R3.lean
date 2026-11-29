import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1
import Mathlib

/-!
# Quasipolynomial density reduction (`R3`) for `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2`

Splits the interval polylogarithmic saving for `r k N` into:
1. `H1`: quasipolynomial decay `C * exp(-c * (log log N)^A)` (`A > 1`) is eventually `≤ 1 / (log N)^3`.
2. `H2`: for `N ≥ 3`, `x / N ≤ 1 / (log N)^3` implies `x ≤ N / (log N)^(1 + 1)`.
3. `H3`: open core asking for a Kelley–Meka-type quasipolynomial density bound on `r k N / N`
   for arbitrarily large `k`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ C c A : ℝ, 0 < C → 0 < c → 1 < A → ∀ᶠ N : ℕ in atTop,
    C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤ 1 / Real.log (N : ℝ) ^ (3 : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 3 ≤ N → x / (N : ℝ) ≤ 1 / Real.log (N : ℝ) ^ (3 : ℝ) →
    x ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + (1 : ℝ))

def H3 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / (N : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H2 := by
  intro hdom hconv hcore K
  obtain ⟨k, hKk, C, c, A, hC, hc, hA, hb⟩ := hcore K
  refine ⟨k, hKk, 1, 1, by norm_num, by norm_num, ?_⟩
  filter_upwards [hb, hdom C c A hC hc hA, eventually_ge_atTop 3] with N hN hle hN3
  rw [one_mul]
  exact hconv N (r k N : ℝ) hN3 (hN.trans hle)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3
