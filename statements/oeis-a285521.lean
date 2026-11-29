import Mathlib

/-!
# OEIS A285521: rows of lexicographically earliest minimum-height convex n-gons

Source: https://oeis.org/A285521

Credit: @max-otc

Row n is the lexicographically earliest sequence f(1..n) of positive integers such that the points (i, f i) are in strictly convex position (an n-gon: no point lies in the convex hull of the others) with minimal height max - min.
Conjunctions stated: (1) even rows have rotational symmetry, formalised as f i + f (n+1-i) being constant; (2) for even n, the max of row n equals the max of row n-1; (3) Kagey's 24th row.
Conventions: values are positive integers, indices 1..n, rows are characterised by the predicate IsRow n f (only values on 1..n matter).
-/

namespace OMA.S_oeis_a285521

/-- The point (i, f i) in the plane. -/
noncomputable def pt (f : ℕ → ℕ) (i : ℕ) : ℝ × ℝ := ((i : ℝ), (f i : ℝ))

/-- Positive values on 1..n and the n points are in strictly convex position. -/
def Valid (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, 1 ≤ f i) ∧
  ∀ i ∈ Finset.Icc 1 n,
    pt f i ∉ convexHull ℝ (pt f '' {j | j ∈ Finset.Icc 1 n ∧ j ≠ i})

/-- Height max - min of f on 1..n. -/
def height (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).sup (fun q => f q.1 - f q.2)

/-- f is the row n: valid, minimal height, and lexicographically earliest among those. -/
def IsRow (n : ℕ) (f : ℕ → ℕ) : Prop :=
  Valid n f ∧ (∀ g, Valid n g → height n f ≤ height n g) ∧
  ¬ ∃ g, Valid n g ∧ height n g = height n f ∧
    ∃ k ∈ Finset.Icc 1 n, (∀ i, 1 ≤ i → i < k → g i = f i) ∧ g k < f k

/-- The 24th row conjectured by Peter Kagey. -/
def row24 : List ℕ :=
  [12, 14, 8, 17, 5, 4, 21, 22, 2, 23, 1, 1, 24, 24, 2, 23, 3, 4, 21, 20, 8, 17, 11, 13]

theorem main :
    (∀ n f, Even n → IsRow n f → ∃ c, ∀ i ∈ Finset.Icc 1 n, f i + f (n + 1 - i) = c) ∧
    (∀ n f g, Even n → 2 ≤ n → IsRow n f → IsRow (n - 1) g →
      (Finset.Icc 1 n).sup f = (Finset.Icc 1 (n - 1)).sup g) ∧
    (∀ f, IsRow 24 f → ∀ i, 1 ≤ i → i ≤ 24 → f i = row24.getD (i - 1) 0) := by
  sorry

end OMA.S_oeis_a285521
