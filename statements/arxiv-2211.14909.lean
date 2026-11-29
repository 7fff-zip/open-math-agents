import Mathlib

/-!
# The ratios of consecutive polyomino counts increase

Source: arXiv:2211.14909
Credit: @jarrettbranch

Let `P(n)` be the number of polyominoes with `n` cells and `λ` Klarner's constant. The paper proves
`P(n) ≥ A n^{-T log n} λ^n`, and notes that *if we assume another popular conjecture that
P(n)/P(n-1) is increasing*, the `log n` can be removed. `main` states that popular conjecture.

Conventions:
* Polyominoes are fixed polyominoes (Klarner's constant is defined from them): finite sets of
  cells of `ℤ × ℤ`, connected through edge-adjacent cells, counted up to translation. Each class
  is counted once through its representative whose least cell, in the order comparing second
  coordinates first and then first coordinates, is `(0, 0)`.
* "`P(n)/P(n-1)` is increasing" is stated for `n ≥ 2` as `P(n)/P(n-1) ≤ P(n+1)/P(n)`, i.e.
  `P(n)^2 ≤ P(n-1) P(n+1)` (all values are positive).
-/

namespace OMA.S_arxiv_2211_14909

/-- The grid graph on `ℤ × ℤ`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun a b => (a.1 = b.1 ∧ (a.2 - b.2 = 1)) ∨ (a.2 = b.2 ∧ (a.1 - b.1 = 1))

/-- `S` is a normalized fixed polyomino. -/
def IsPoly (S : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ S ∧ (∀ c ∈ S, 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)) ∧
    (grid.induce (S : Set (ℤ × ℤ))).Connected

/-- `P(n)`: the number of fixed polyominoes with `n` cells. -/
noncomputable def P (n : ℕ) : ℕ := Nat.card {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S}

/-- The conjecture that `P(n)/P(n-1)` is increasing. -/
theorem main : ∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n - 1) * P (n + 1) := by
  sorry

end OMA.S_arxiv_2211_14909
