import Mathlib

/-!
# MO 390748: flattening a Bruhat interval along a fixed point value

Source: https://mathoverflow.net/questions/390748
Credit: Sudharsan Rajendiran

For `σ₀ ∈ S_N` and fixed `i, j` let `[e, σ₀]_i^j = {σ ≤ σ₀ | σ(i) = j}` (strong Bruhat order).
Flattening removes the entry `(i, j)` and standardizes the remaining entries, giving a subset of
`S_{N-1}`. The question asks whether the flattened set is always a Bruhat interval `[e, σ₀']`;
this fails in general (`[e, 3412]_2^2` flattens to `{e, 132, 213}`), and the asker reports that
computer experiments suggest it is true when `σ₀` avoids the pattern `3412`. We state this
conjecture: if `σ₀` avoids `3412` and `[e, σ₀]_i^j` is nonempty, its flattening equals
`[e, σ₀']` for some `σ₀' ∈ S_{N-1}` (checked for `N ≤ 5`).

Conventions: `N = M + 1` and permutations are `Equiv.Perm (Fin N)` (0-based). The Bruhat order is
given by the standard tableau criterion: `σ ≤ τ` iff for all `i, j`,
`#{a ≤ i | σ a ≥ j} ≤ #{a ≤ i | τ a ≥ j}`. The nonemptiness hypothesis is needed since an empty
set is never an interval. Flattened permutations are compared as functions `Fin M → ℕ`
(one-line notation, 0-based values): the flattening of `σ` sends `k` to the value of
`σ (i.succAbove k)`, decreased by one if it exceeds `j`.
-/

namespace OMA.S_mo_390748

/-- The strong Bruhat order on `S_N`, via the tableau (rank) criterion. -/
def Bruhat {N : ℕ} (s t : Equiv.Perm (Fin N)) : Prop :=
  ∀ i j : Fin N, (Finset.univ.filter (fun a => a ≤ i ∧ j ≤ s a)).card ≤
    (Finset.univ.filter (fun a => a ≤ i ∧ j ≤ t a)).card

/-- `σ` avoids the pattern `3412`. -/
def Avoids3412 {N : ℕ} (s : Equiv.Perm (Fin N)) : Prop :=
  ¬ ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧ s c < s d ∧ s d < s a ∧ s a < s b

/-- The flattening of `σ` at position `i` (removing the entry `(i, σ i)`), in one-line notation,
standardized relative to the removed value `j`. -/
def flat {M : ℕ} (i j : Fin (M + 1)) (s : Equiv.Perm (Fin (M + 1))) : Fin M → ℕ :=
  fun k => (s (i.succAbove k) : ℕ) - (if j < s (i.succAbove k) then 1 else 0)

theorem main :
    ∀ M : ℕ, ∀ s₀ : Equiv.Perm (Fin (M + 1)), Avoids3412 s₀ →
      ∀ i j : Fin (M + 1), (∃ s, Bruhat s s₀ ∧ s i = j) →
        ∃ t : Equiv.Perm (Fin M),
          {g : Fin M → ℕ | ∃ s, Bruhat s s₀ ∧ s i = j ∧ g = flat i j s} =
            {g : Fin M → ℕ | ∃ r : Equiv.Perm (Fin M), Bruhat r t ∧ g = fun k => (r k : ℕ)} := by
  sorry

end OMA.S_mo_390748
