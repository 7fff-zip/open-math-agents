import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R1.H1.R1.H4.R31.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R3.H2.R1.H4.

/-!
# Large energy of the derivative spectrum gives many popular differences

The leaf `R3.H2.R2.H1.R1.H1.R1.H4` assumes that the derivative spectrum `ξ : ZMod q → ZMod q`
has additive-quadruple energy at least `c₁ α ^ K₁ q ^ 3`, i.e. many quadruples
`(h₁, h₂, h₃, h₄)` with `h₁ + h₂ = h₃ + h₄` and `ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄`. This reduction
performs the first step of the Balog-Szemerédi-Gowers / Freiman linearization argument:
large energy of the graph of `ξ` forces many popular differences.

* `H1` (popular differences, provable). For `t : ℝ`, if the energy of the graph of `ξ` is
  at least `t q ^ 3`, then there is a set `D` of at least `t q / 2` shifts `a` such that, for
  each `a ∈ D`, some value `b` is taken by the difference `ξ (h + a) - ξ h` for at least
  `t q / 2` values of `h`. Proof: the map `(h₁, h₂, h₃, h₄) ↦ (h₁ - h₃, h₃, h₂)` injects the
  energy quadruples into the triples `(a, h, h')` with `ξ (h + a) - ξ h = ξ (h' + a) - ξ h'`,
  so the energy is at most `∑ a ∑ h cnt (a, ξ (h + a) - ξ h)`. Shifts outside `D` contribute
  less than `q (t q / 2)` each, shifts in `D` at most `q ^ 2`, and Markov's inequality gives
  `|D| ≥ t q / 2`.
* `H2` (open core). The leaf with the energy premise replaced by this popular-difference
  structure (with `t = c₁ α ^ K₁`).

`main`: apply `H2` with the same `c₁, K₁`; given the leaf's premise, `H1` with
`t = c₁ α ^ K₁` turns the energy bound into the popular-difference data required by `H2`.

Relation to the leaf. `H2` is an equivalent reformulation of the leaf, not a strengthening:
a popular-difference set `D` gives energy at least
`∑_{a ∈ D} cnt (a, b_a) ^ 2 ≥ (t q / 2) ^ 3`, so the leaf at parameters `(c₁ ^ 3 / 8, 3 K₁)`
implies `H2` at `(c₁, K₁)`. The remaining research step is Balog-Szemerédi-Gowers and
Freiman's theorem on the popular-difference set, followed by a quadratic-phase density
increment.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R1_H4_R1

open Filter Real Finset
open scoped BigOperators NNReal

/-- Markov / pigeonhole: large additive energy of the graph of `ξ` gives many shifts `a`
with a popular value of the difference `ξ (h + a) - ξ h`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (ξ : ZMod q → ZMod q) (t : ℝ),
    t * (q : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) →
    ∃ D : Finset (ZMod q), t * (q : ℝ) / 2 ≤ (D.card : ℝ) ∧
      ∀ a ∈ D, ∃ b : ZMod q, t * (q : ℝ) / 2 ≤
        (((Finset.univ : Finset (ZMod q)).filter (fun h => ξ (h + a) - ξ h = b)).card : ℝ)

/-- Super-polylogarithmic 4-AP existence in `ZMod q` from derivative-spectrum correlation
together with many popular differences of `ξ`. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ (ξ : ZMod q → ZMod q) (D : Finset (ZMod q)),
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) / 2 ≤ (D.card : ℝ) ∧
          ∀ a ∈ D, ∃ b : ZMod q, c₁ * α ^ K₁ * (q : ℝ) / 2 ≤
            (((Finset.univ : Finset (ZMod q)).filter (fun h => ξ (h + a) - ξ h = b)).card : ℝ)) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R1.H4 := by
  intro hpop hopen c₁ K₁ hc₁
  obtain ⟨A, c, hA, hc, hev⟩ := hopen c₁ K₁ hc₁
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with q hq
  intro hfact E α f hdense hcorr
  obtain ⟨ξ, hξ, hen⟩ := hcorr
  have hq0 : NeZero q := ⟨hfact.out.ne_zero⟩
  obtain ⟨D, hD, hDpop⟩ := hpop q ξ _ hen
  exact hq E hdense ⟨ξ, D, hξ, hD, hDpop⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R1_H4_R1
