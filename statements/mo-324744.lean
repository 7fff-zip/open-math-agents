import Mathlib

/-!
# MO 324744: a determinant equal to the square of a sum of determinants

Source: https://mathoverflow.net/questions/324744
Credit: Sudharsan Rajendiran

Let `δ_{n-1} = (n-1, n-2, ..., 1, 0)` be the staircase partition. The question asks whether
1. `det[C(i+j-1, 2j-i-1) + C(i+j-2, 2j-i-2)]_{i,j=1}^n =
   (Σ_{λ ⊆ δ_{n-1}} det[C(n-i, λ_j - j + i)]_{i,j=1}^n)^2`, and
2. `det[C(i+j-2, 2j-i-1)]_{i,j=1}^n = Σ_{λ ⊆ δ_{n-1}} (det[C(n-i, λ_j - j + i)]_{i,j=1}^n)^2`.
We state both identities for every `n ≥ 1` (checked numerically for `n ≤ 7`).

Conventions: matrices are indexed by `Fin n` and the 1-based indices are `i + 1`, `j + 1`.
Binomial coefficients with a negative lower index are `0` (`cz a b` below); upper indices are
natural numbers here. A partition `λ ⊆ δ_{n-1}` is a weakly decreasing `λ : Fin n → ℕ` with
`λ_i ≤ n - i` in 1-based indexing, i.e. `λ i < n - i` for `i : Fin n`.
-/

namespace OMA.S_mo_324744

/-- The binomial coefficient `C(a, b)` for an integer lower index (zero if `b < 0`). -/
def cz (a : ℕ) (b : ℤ) : ℤ :=
  if 0 ≤ b then (a.choose b.toNat : ℤ) else 0

/-- The partitions `λ` contained in the staircase `δ_{n-1}`, as weakly decreasing `Fin n → ℕ`. -/
def stair (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => Finset.range (n - i)).filter
    (fun l => ∀ i j : Fin n, i ≤ j → l j ≤ l i)

/-- `det[C(n-i, λ_j - j + i)]_{i,j=1}^n`. -/
def D (n : ℕ) (l : Fin n → ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n =>
    cz (n - ((i : ℕ) + 1)) ((l j : ℤ) - ((j : ℤ) + 1) + ((i : ℤ) + 1))).det

/-- The left-hand matrix of Question 1. -/
def M1 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n =>
    cz ((i : ℕ) + 1 + ((j : ℕ) + 1) - 1) (2 * ((j : ℤ) + 1) - ((i : ℤ) + 1) - 1) +
      cz ((i : ℕ) + 1 + ((j : ℕ) + 1) - 2) (2 * ((j : ℤ) + 1) - ((i : ℤ) + 1) - 2)

/-- The left-hand matrix of Question 2. -/
def M2 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n =>
    cz ((i : ℕ) + 1 + ((j : ℕ) + 1) - 2) (2 * ((j : ℤ) + 1) - ((i : ℤ) + 1) - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (M1 n).det = (∑ l ∈ stair n, D n l) ^ 2 ∧
        (M2 n).det = ∑ l ∈ stair n, D n l ^ 2 := by
  sorry

end OMA.S_mo_324744
