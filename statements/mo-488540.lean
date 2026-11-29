import Mathlib

/-!
# The h-vector of the polytope of partitions ends in floor(n/2) + 1 ones

Source: https://mathoverflow.net/questions/488540
Credit: Sudharsan Rajendiran

Let `P_n` be the convex hull in `ℝ^n` of all partitions of `n` (a partition
`λ_1 ≥ λ_2 ≥ ... ≥ λ_n ≥ 0` with `∑ λ_i = n` is viewed as a point of `ℝ^n`); it has dimension
`n - 1`. Let `f_i` be the number of `i`-dimensional faces of `P_n`, with `f_{-1} = 1` for the empty
face, and define the h-vector `(h_0, ..., h_{n-1})` by
`∑_{i=0}^{n-1} f_{i-1} (x-1)^{n-1-i} = ∑_{i=0}^{n-1} h_i x^{n-1-i}`. Charles Wang computed it for
`n ≤ 15` and found that its last `⌊n/2⌋ + 1` entries are all equal to `1`; the question asks for a
proof that this holds for every `n`.

Conventions: points are `Fin n → ℝ`; partitions are antitone `λ : Fin n → ℕ` with sum `n`. The
nonempty faces of the polytope are its nonempty exposed subsets (`IsExposed ℝ P F`, which includes
`P` itself), and the dimension of a face `F` is `Module.finrank ℝ (vectorSpan ℝ F)`; `f i` counts
the nonempty faces of dimension `i`. The left side of the defining identity is the integer
polynomial `hPoly n`, and `h_i` is its coefficient of `x^{n-1-i}`, so the claim
`h_i = 1` for `n - 1 - ⌊n/2⌋ ≤ i ≤ n - 1` says that the coefficients of `x^0, ..., x^{⌊n/2⌋}` are
`1`. We state it for all `n ≥ 1`.
-/

namespace OMA.S_mo_488540

/-- The partitions of `n`, as points of `ℝ^n` (parts in nonincreasing order, padded with zeros). -/
def partitionPoints (n : ℕ) : Set (Fin n → ℝ) :=
  {v | ∃ l : Fin n → ℕ, Antitone l ∧ ∑ i, l i = n ∧ v = fun i => (l i : ℝ)}

/-- The polytope of partitions `P_n`. -/
def polytope (n : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ (partitionPoints n)

/-- `f n i`: the number of `i`-dimensional faces of `P_n`. -/
noncomputable def f (n i : ℕ) : ℕ :=
  {F : Set (Fin n → ℝ) | IsExposed ℝ (polytope n) F ∧ F.Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ F) = i}.ncard

open Polynomial in
/-- `∑_{i=0}^{n-1} f_{i-1} (x-1)^{n-1-i}`, with `f_{-1} = 1`. -/
noncomputable def hPoly (n : ℕ) : ℤ[X] :=
  (X - 1) ^ (n - 1) + ∑ i ∈ Finset.Ico 1 n, (f n (i - 1) : ℤ[X]) * (X - 1) ^ (n - 1 - i)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j ≤ n / 2 → (hPoly n).coeff j = 1 := by
  sorry

end OMA.S_mo_488540
