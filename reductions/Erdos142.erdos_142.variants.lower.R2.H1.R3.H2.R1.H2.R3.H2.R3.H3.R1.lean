import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3_H2_R3
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R2.H2.R3.H3.R31.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R3.H2.R3.H3.

/-!
# Averaged Gowers Cauchy-Schwarz energy for the 3-fold derivative spectrum (`k = 6`)

The leaf `R3.H2.R2.H2.R2.H2.R3.H3` is a conjunction. Its first conjunct asks for 6-APs in dense
`E ⊆ ZMod q` whose balanced function `f` has a large 3-fold derivative spectrum: there is
`ξ h₁ h₂ h₃` with `q ^ 5 θ ≤ Σ_{h₁ h₂ h₃} |Σ_x g3 h₁ h₂ h₃ x e(x ξ h₁ h₂ h₃ / q)| ^ 2`, where
`θ = (α ^ 6 / 12) ^ 32`. Its second conjunct is the bound for `k = 5` and `k ≥ 7`.

By definition `g3 h₁ h₂ h₃ x = g x * g (x + h₃)` with `g := g2 h₁ h₂`, and `|g| ≤ 1`.
So for each pair `(h₁, h₂)` the inner sum over `h₃` is a 1-fold derivative-spectrum sum `S` of
`g` with frequency map `ξ h₁ h₂`.

* `H1` (provable: averaged energy). The 1-fold Gowers Cauchy-Schwarz inequality
  `S ^ 4 ≤ p ^ 9 Q`, where `Q` counts additive quadruples `r₁ + r₂ = r₃ + r₄` that `ξ h₁ h₂` maps
  to additive quadruples, holds slice by slice. Holder over the `p ^ 2` pairs gives
  `(Σ S) ^ 4 ≤ p ^ 6 Σ S ^ 4`, hence `p ^ 5 θ ≤ Σ S` implies `θ ^ 4 p ^ 5 ≤ Σ_{h₁ h₂} Q`.
  The slice lemma is the argument of the merged step `R3.H2.R1.H2.R3.H1.R2.H2` (its namespace
  `W`), used here without its correlation hypothesis, for each slice.
* `H2` (open core). The leaf, with the averaged energy conclusion added to the hypothesis of the
  first conjunct; the second conjunct is unchanged. It has a stronger antecedent than the leaf,
  so it is formally weaker than the leaf; given `H1` it is equivalent to it. It stays
  research-level: this is the `U ^ 5` (6-AP) stage of Gowers' inverse argument, where one must
  turn large average additive energy of the spectrum slices into a structured `ξ`.

`main`: keep `A` and `c`; given `E` and `ξ` with the correlation bound, `H1` applied to the
balanced function (`|f| ≤ 1`) with `θ = (α ^ 6 / 12) ^ 32 ≥ 0` supplies the energy bound, and
`H2` then gives the 6-AP.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3_H2_R3_H3_R1

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Slice-averaged additive energy of the 3-fold derivative spectrum (Gowers Cauchy-Schwarz). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (θ : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ θ →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    ∀ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 5 * θ ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      θ ^ 4 * (p : ℝ) ^ 5 ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ h₂ r.1 + ξ h₁ h₂ r.2.1 = ξ h₁ h₂ r.2.2.1 + ξ h₁ h₂ r.2.2.2)).card : ℕ) : ℝ)

/-- Open core: the leaf with the averaged spectrum energy added to the `k = 6` hypothesis. -/
def H2 : Prop :=
( ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
        ((α ^ 6 / 12) ^ 32) ^ 4 * (q : ℝ) ^ 5 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ h₂ r.1 + ξ h₁ h₂ r.2.1 = ξ h₁ h₂ r.2.2.1 + ξ h₁ h₂ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
  ( ∀ k : ℕ, (k = 5 ∨ 7 ≤ k) → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)))

lemma balanced_abs_le_one' {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3_H2_R3.H3 := by
  intro h1 ⟨⟨A, c, hA, hc, hev⟩, hrest⟩
  refine ⟨⟨A, c, hA, hc, ?_⟩, hrest⟩
  filter_upwards [hev] with q hq
  intro _ E α f g1 g2 g3 hdense ⟨ξ, hcorr⟩
  exact hq E hdense ⟨ξ, hcorr,
    h1 q (fun x => (if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (q : ℝ))
      ((((E.card : ℝ) / (q : ℝ)) ^ 6 / 12) ^ 32) (fun x => balanced_abs_le_one' E x)
      (by positivity) ξ hcorr⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3_H2_R3_H3_R1
