import Mathlib

/-!
# OEIS A246073: Permutations p of [2n] with p^n(i) = i for all i in [n]

Source: https://oeis.org/A246073
Credit: Sudharsan Rajendiran

A246073(n), offset 0, is the number of permutations `p` of `[2n]` with `p^n(i) = i` for every
`i ∈ [n]`. Vaclav Kotesovec conjectured (Aug 14 2014) that
`liminf_(n→∞) a(n) / (((n-1)!)^2 4^(n-1) / √n) = 1.128...`.

Conventions: `[2n]` is `Fin (2n)` and `[n]` is the set of its first `n` elements (`i.val < n`).
The truncated constant `1.128...` is read as a real number `L` with `1.128 ≤ L < 1.129`, and
`liminf = L` is spelled out: for every `ε > 0`, eventually the ratio exceeds `L - ε`, and frequently
it is below `L + ε` (this also asserts that the liminf is finite).
-/

namespace OMA.S_oeis_a246073

/-- A246073(n): permutations `p` of `Fin (2n)` with `p^n(i) = i` for all `i < n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n)) =>
    ∀ i : Fin (2 * n), i.val < n → (p ^ n) i = i)).card

/-- The normalized ratio `a(n) / (((n-1)!)^2 4^(n-1) / √n)`. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  (a n : ℝ) / (((Nat.factorial (n - 1) : ℝ)) ^ 2 * 4 ^ (n - 1) / Real.sqrt n)

theorem main :
    ∃ L : ℝ, 1.128 ≤ L ∧ L < 1.129 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, L - ε < ratio n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop, ratio n < L + ε) := by
  sorry

end OMA.S_oeis_a246073
