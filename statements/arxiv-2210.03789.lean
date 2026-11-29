import Mathlib

/-!
# The VC-dimension of quadratic residues in finite fields

Source: https://arxiv.org/abs/2210.03789 (Brian McDonald, Anurag Sahay and Emmett L. Wyman,
"The VC dimension of quadratic residues in finite fields"). Abstract: "We conjecture that as
`q → ∞`, the squares have the maximum possible VC-dimension, viz. `(1+o(1)) log₂ q`."

Conventions, following Section 1 of the paper:
* `S_q = {x² : x ∈ 𝔽_q^×}` is the set of nonzero squares, viewed as a subset of the additive
  group `(𝔽_q, +)`.
* `S_q` shatters `Y ⊆ 𝔽_q` if for every `A ⊆ Y` there is a translate `x ∈ 𝔽_q` with
  `A = Y ∩ (S_q + x)`. The paper counts `0` as "half" an element of `S_q`, and for this it
  adds the requirement `x ∉ Y`, which is included here. (With `x ∉ Y` the point `0 + x` never
  lies in `Y`, so the half-weight of `0` plays no role.) Note `y ∈ S_q + x ↔ y - x ∈ S_q`.
* `VCdim(S_q)` is the largest size of a shattered set. The paper shows
  `VCdim(S_q) ≤ log₂ q` (two different subsets need two different translates).
* `q` ranges over odd prime powers: in characteristic `2` every element is a square, so
  `S_q = 𝔽_q^×` shatters no nonempty set under the paper's convention and the conjecture would
  fail trivially. A finite field is determined up to isomorphism by `q`, so `q → ∞` is
  expressed by quantifying over all finite fields of odd characteristic with `q ≥ Q`.

`VCdim(S_q) = (1 + o(1)) log₂ q` is stated as: for every `ε > 0`, for all sufficiently large odd
`q`, some shattered set has at least `(1 - ε) log₂ q` elements and every shattered set has at
most `(1 + ε) log₂ q` elements. (The paper's Conjecture 1.3, about the testing dimension, is
stronger; the source of this entry is the abstract's statement.)

Credit: @Evyrrun
-/

namespace OMA.S_arxiv_2210_03789

/-- `y` lies in `S_q = {x² : x ≠ 0}`. -/
def IsNonzeroSquare {F : Type} [Field F] (y : F) : Prop := y ≠ 0 ∧ IsSquare y

/-- `S_q` shatters `Y`, with the paper's requirement that the translate lies outside `Y`. -/
def Shatters {F : Type} [Field F] (Y : Finset F) : Prop :=
  ∀ A ⊆ Y, ∃ x : F, x ∉ Y ∧ ∀ y ∈ Y, (y ∈ A ↔ IsNonzeroSquare (y - x))

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
      Q ≤ Fintype.card F →
        (∃ Y : Finset F, Shatters Y ∧
            (1 - ε) * Real.logb 2 (Fintype.card F) ≤ (Y.card : ℝ)) ∧
          ∀ Y : Finset F, Shatters Y →
            (Y.card : ℝ) ≤ (1 + ε) * Real.logb 2 (Fintype.card F) := by
  sorry

end OMA.S_arxiv_2210_03789
