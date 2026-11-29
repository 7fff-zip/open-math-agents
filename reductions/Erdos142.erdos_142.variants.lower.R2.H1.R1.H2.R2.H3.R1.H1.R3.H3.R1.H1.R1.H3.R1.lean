import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R3.H3.R1.H1.R1.H3.

/-!
# Averaged Gowers Cauchy-Schwarz energy for the 2-fold derivative spectrum (k = 5)

The leaf `R3.H2.R2.H2.R1.H1.R1.H3` asks for a 5-AP in every dense `E ⊆ ZMod q` whose balanced
function `f = 1_E - α` has a large 2-fold derivative spectrum: for some phases `ξ h₁ h₂`,
`Σ_{h₁, h₂} |Σ_x f(x) f(x+h₁) f(x+h₂) f(x+h₁+h₂) e(x ξ(h₁,h₂) / q)| ^ 2 ≥ q ^ 4 θ` with
`θ = (α ^ 5 / 10) ^ 16`. This reduction performs the next stage of Gowers' `U^4` inverse
argument: it passes from the 2-fold spectrum to large average additive energy of the slices
`ξ h₁ : ZMod q → ZMod q`.

* `H1` (provable, averaged Gowers Cauchy-Schwarz energy). For `|f| ≤ 1`, `θ ≥ 0` and any
  `ξ`, if the 2-fold spectrum sum is at least `p ^ 4 θ`, then
  `Σ_{h₁} Q(ξ h₁) ≥ θ ^ 4 p ^ 4`, where `Q(φ)` is the number of additive quadruples
  `a + b = c + d` with `φ a + φ b = φ c + φ d`. Proof: fixing `h₁` and setting
  `g x = f x f (x + h₁)`, the inner sum over `h₂` is the 1-fold spectrum sum `S(h₁)` of `g`
  for the phase `ξ h₁`, and the 1-fold Gowers Cauchy-Schwarz chain gives
  `S(h₁) ^ 4 ≤ p ^ 9 Q(ξ h₁)` for every `h₁`. The power mean inequality over the `p` values of
  `h₁` gives `(Σ S) ^ 4 ≤ p ^ 3 Σ S ^ 4`, hence `p ^ 16 θ ^ 4 ≤ p ^ 12 Σ Q`. The 1-fold chain is
  the one of the merged step `R3.H2.R1.H2.R3.H1.R2.H2` (k = 4); its code is reused there.
* `H2` (open core). The leaf with the energy conclusion of `H1` added as an extra conjunct to its
  hypothesis. It is therefore formally weaker than the leaf, and together with `H1` it is
  equivalent to it. Proving it would continue Gowers' argument (popular `h₁`, Balog-Szemeredi-
  Gowers and Freiman on each slice, quadratic density increment) with super-polylogarithmic
  bounds, which is open for 5-APs. This follows the pattern of the merged reduction
  `R3.H2.R1.H2.R3.H1.R2` for k = 4.

`main`: the extra conjunct is supplied by `H1` with `θ = (α ^ 5 / 10) ^ 16 ≥ 0`, using
`|1_E - α| ≤ 1` (the parent lemma `balanced_abs_le_one`, copied here).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1_H3_R1

open Filter Real Finset
open scoped BigOperators

/-- Averaged Gowers Cauchy-Schwarz: a large 2-fold derivative spectrum forces large average
additive energy of the slices `ξ h₁`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (θ : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ θ →
    ∀ ξ : ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 4 * θ ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      θ ^ 4 * (p : ℝ) ^ 4 ≤
        ∑ h₁ : ZMod p,
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)

/-- Open core: super-polylogarithmic 5-AP existence from a large 2-fold derivative spectrum
together with large average additive energy of its slices. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
        ((α ^ 5 / 10) ^ 16) ^ 4 * (q : ℝ) ^ 4 ≤
          ∑ h₁ : ZMod q,
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

lemma balanced_abs_le_one' {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨A, c, hA, hc, hev⟩ := h2
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with q hq
  intro _ E α f hdense hspec
  obtain ⟨ξ, hcorr⟩ := hspec
  have hθ : (0 : ℝ) ≤ (α ^ 5 / 10) ^ 16 := Even.pow_nonneg (by decide) _
  exact hq E hdense ⟨ξ, hcorr,
    h1 q f _ (fun x => balanced_abs_le_one' E x) hθ ξ hcorr⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1_H3_R1
