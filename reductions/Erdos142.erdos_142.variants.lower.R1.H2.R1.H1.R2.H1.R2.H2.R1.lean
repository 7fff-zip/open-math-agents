import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-!
H1 counts selected one-based progression indices by the cardinality of the
physical progression intersected with S. Positive common difference and
indices at least one give injectivity. H2 retains the cyclic-to-integer
halving density increment, measuring its new density with that intersection
count. Main converts positivity and logarithmic density through H1. The
spectral premise and the open density-increment estimate are retained.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1
open Filter Real Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a q M : ℕ), 0 < q →
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card =
      (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card

def H2 : Prop :=
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      (q : ℝ) ^ 5 * (δ ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) →
    ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
      let U := ((Finset.Icc 1 M).image (fun i => a + (i - 1) * r)) ∩ S
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro count core
  obtain ⟨D, L, T, hD, hstep⟩ := core
  refine ⟨D, L, T, hD, ?_⟩
  intro N S hN hsub hpos
  dsimp only
  intro hT hbudget hspectral
  obtain ⟨a, q, M, hq, hM, hinside, hrest⟩ :=
    hstep N S hN hsub hpos hT hbudget hspectral
  refine ⟨a, q, M, hq, hM, hinside, ?_⟩
  dsimp only at hrest ⊢
  rw [count S a q M hq]
  exact hrest

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1
