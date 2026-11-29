import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2
import Mathlib

/-!
# Quasipolynomial density reduction (`R3`) for `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2`

Splits the cyclic polylogarithmic AP-free saving into three steps:
1. `H1`: any quasipolynomial decay `C * exp(-c * (log log p)^A)` (`A > 1`) is eventually at most
   `1 / (log p)^3`.
2. `H2`: for `p ≥ 3`, density bound `x / p ≤ 1 / (log p)^3` implies `x ≤ p / (log p)^(1 + 1)`.
3. `H3`: open core asking for a Kelley–Meka-type quasipolynomial density bound in `ZMod p` for
   arbitrarily large `k`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3

open Filter

def H1 : Prop :=
  ∀ C c A : ℝ, 0 < C → 0 < c → 1 < A → ∀ᶠ p : ℕ in atTop,
    C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ)

def H2 : Prop :=
  ∀ (p : ℕ) (x : ℝ), 3 ≤ p → x / (p : ℝ) ≤ 1 / Real.log (p : ℝ) ^ (3 : ℝ) →
    x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ))

def H3 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) / (p : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H2 := by
  intro hdom hconv hcore K
  obtain ⟨k, hKk, C, c, A, hC, hc, hA, hb⟩ := hcore K
  refine ⟨k, hKk, 1, by norm_num, ?_⟩
  filter_upwards [hb, hdom C c A hC hc hA, eventually_ge_atTop 3] with p hp hle hp3 hprime E hfree
  exact hconv p (E.card : ℝ) hp3 ((hp hprime E hfree).trans hle)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
