import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3
import Mathlib

/-!
H1 counts additive quadruples of the graph of a function on ZMod p by
the finite average of their indicator, with exact denominator p^4.
H2 retains the open progression-existence rule with its additive-energy
premise expressed as p times that probability. Main uses H1 and clears
the positive powers of p to recover this premise from the original count.
The Fourier-correlation premise and open existence conclusion are retained.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3_H2_R3
open Filter Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p),
    (𝔼 q : ZMod p × ZMod p × ZMod p × ZMod p,
      if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
        ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 then (1 : ℝ) else 0) =
      ((univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
        ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) / (p : ℝ) ^ 4

def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ E : Finset (ZMod p),
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (E.card : ℝ) →
        (∃ ξ : ZMod p → ZMod p,
          (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ ≤ (p : ℝ) *
            (𝔼 q : ZMod p × ZMod p × ZMod p × ZMod p,
              if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
                ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 then (1 : ℝ) else 0)) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3.H2 := by
  intro normalize core c₁ K₁ hc₁
  obtain ⟨c, ε, hc, hε, hε1, hstep⟩ := core c₁ K₁ hc₁
  refine ⟨c, ε, hc, hε, hε1, ?_⟩
  filter_upwards [hstep] with p hp
  intro hpprime E
  dsimp only
  intro hdensity hdata
  apply hp E hdensity
  obtain ⟨ξ, hcorr, henergy⟩ := hdata
  refine ⟨ξ, hcorr, ?_⟩
  rw [normalize p ξ]
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hid (z : ℝ) : (p : ℝ) * (z / (p : ℝ) ^ 4) = z / (p : ℝ) ^ 3 := by
    field_simp
  rw [hid]
  exact (le_div_iff₀ (pow_pos hpR 3)).mpr henergy

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R3_H2_R3
