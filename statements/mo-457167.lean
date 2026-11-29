import Mathlib

/-!
# Continuous version of the union-closed sets conjecture

Source: https://mathoverflow.net/questions/457167

Let `F = {f_1, ..., f_n}` be a set of `n` distinct continuous functions `[0,1] → [0,1]` that is
closed under pointwise maximum. As a starting point for a continuous version of the
union-closed sets conjecture, the question proposes: for every such `F` there is
`x_0 ∈ [0,1]` with
`∑ f_i(x_0) ≥ n (max_i f_i(x_0) - min_i f_i(x_0)) / 2`.

The asker later observed in a comment that this is false, with the three constant functions
`1, 2/10, 1/10`: their sum is `13/10 < 27/20 = 3 (1 - 1/10) / 2` at every point.

Formalized here: the proposed inequality fails for some such family. The family is indexed
by `Fin n` with distinct members, and `max_i f_i(x_0) - min_i f_i(x_0)` is written as the
largest difference `f_i(x_0) - f_j(x_0)`, so the inequality reads
`∀ i j, n (f_i(x_0) - f_j(x_0)) / 2 ≤ ∑ k, f_k(x_0)`.
-/

namespace OMA.S_mo_457167

/-- The closed unit interval. -/
abbrev I01 : Type := Set.Icc (0 : ℝ) 1

/-- The proposed starting-point inequality for every finite max-closed family of distinct
continuous functions `[0,1] → [0,1]`. -/
def StartingPoint : Prop :=
  ∀ (n : ℕ) (f : Fin n → C(I01, I01)), 0 < n → Function.Injective f →
    (∀ i j, ∃ k, ∀ x, max (f i x : ℝ) (f j x) = f k x) →
    ∃ x₀ : I01, ∀ i j, (n : ℝ) * ((f i x₀ : ℝ) - f j x₀) / 2 ≤ ∑ k, (f k x₀ : ℝ)

theorem main : ¬ StartingPoint := by
  sorry

end OMA.S_mo_457167
