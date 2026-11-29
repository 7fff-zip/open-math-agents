import Mathlib

/-!
# OEIS A347600: ranks of Seidel permutations; their number conjecturally equals A005439

Source: https://oeis.org/A347600
Credit: Sudharsan Rajendiran

Let `M` be the `2n × 2n` matrix with `M(j, k) = floor((2j - k - 1) / (2n))`. A Seidel permutation
of order `n` is a permutation `σ` of `{1, ..., 2n}` such that `Product_{k=1..2n} M(k, σ(k))` does
not vanish; A347600 lists their lexicographic ranks. Let `P(n)` be the number of Seidel permutations
of order `n`. The entry conjectures that `P(n) = A005439(n)` (the Genocchi medians
`1, 1, 2, 8, 56, 608, ...`).

Conventions: `n ≥ 1`; indices are 1-based, so for `σ : Equiv.Perm (Fin (2n))` the factor for
`i : Fin (2n)` is `M(i + 1, σ(i) + 1)`; the floor is taken in `ℚ`. A005439(n) for `n ≥ 1` is defined
by the formula from its entry (see A058942): `a(n) = T(n, 1)` where `T(1, x) = 1` and
`T(n, x) = (x+1)((x+1) T(n-1, x+1) - x T(n-1, x))`, evaluated at integers; here `genT m x` is
`T(m + 1, x)`.
-/

namespace OMA.S_oeis_a347600

/-- The matrix entry `M(j, k) = floor((2j - k - 1) / (2n))`. -/
def M (n : ℕ) (j k : ℕ) : ℤ :=
  ⌊((2 * (j : ℤ) - k - 1 : ℤ) : ℚ) / (2 * n : ℚ)⌋

/-- `σ` is a Seidel permutation of order `n`: the product of `M(k, σ(k))` is nonzero. -/
def IsSeidel (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∏ i : Fin (2 * n), M n (i.val + 1) ((σ i).val + 1) ≠ 0

open Classical in
/-- `P(n)`: the number of Seidel permutations of order `n`. -/
noncomputable def P (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) => IsSeidel n σ).card

/-- `genT m x = T(m + 1, x)` with `T(1, x) = 1` and
`T(n, x) = (x+1)((x+1) T(n-1, x+1) - x T(n-1, x))`. -/
def genT : ℕ → ℤ → ℤ
  | 0, _ => 1
  | m + 1, x => (x + 1) * ((x + 1) * genT m (x + 1) - x * genT m x)

/-- A005439(n) for `n ≥ 1`: the Genocchi median `T(n, 1)`. -/
def genocchiMedian (n : ℕ) : ℤ :=
  genT (n - 1) 1

theorem main : ∀ n : ℕ, 1 ≤ n → (P n : ℤ) = genocchiMedian n := by
  sorry

end OMA.S_oeis_a347600
