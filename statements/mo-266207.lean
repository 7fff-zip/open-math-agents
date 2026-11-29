import Mathlib

/-!
# Extremal antisymmetric 1-x matrices of prime order 4k - 1

Source: https://mathoverflow.net/questions/266207
Credit: Sudharsan Rajendiran

An antisymmetric 1-x matrix is an `n × n` matrix with zero diagonal and `{m_ij, m_ji} = {1, x}` for
all `i ≠ j`. A polynomial `f` dominates `g` (both with positive leading coefficient) if it has larger
degree or lexicographically larger coefficients, equivalently `f(x) ≥ g(x)` for all large `x`.
Conjecture (asker, from experiments): for a prime `n = 4k - 1`, the dominant determinant of such
matrices is `(2k-1)(x+1)[k x^2 - (2k-1) x + k]^(2k-1)`, and it is attained by a matrix which, after
suitable row and column permutations, can be written in a unique way (up to the transposition
`1 ↔ x`) as a circulant matrix.

Conventions: matrices have entries in `ℤ[X]`, indexed by `Fin n`. Dominance is stated as eventual
comparison of the integer values. The circulant with first row `c` is `circ c i j = c (j - i)`
(subtraction in `Fin n`, i.e. mod `n`); swapping `1 ↔ x` in an antisymmetric circulant `circ c` gives
`circ (fun m => c (-m))`, its transpose. The uniqueness part is read as: there is a circulant `circ c`
with the dominant determinant such that, for every matrix `M` with the dominant determinant, the
antisymmetric circulants obtainable from `M` by row and column permutations are exactly `circ c`
and its `1 ↔ x` transpose.
-/

namespace OMA.S_mo_266207

open Polynomial

/-- `M` is an antisymmetric 1-x matrix. -/
def IsA (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ[X]) : Prop :=
  ∀ i j, (i = j → M i j = 0) ∧
    (i ≠ j → (M i j = 1 ∧ M j i = X) ∨ (M i j = X ∧ M j i = 1))

/-- The circulant matrix with first row `c`. -/
def circ (n : ℕ) (c : Fin n → ℤ[X]) : Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j => c (j - i)

/-- The conjectured dominant determinant `(2k-1)(x+1)[k x^2 - (2k-1) x + k]^(2k-1)`. -/
noncomputable def D (k : ℕ) : ℤ[X] :=
  C ((2 * k - 1 : ℕ) : ℤ) * (X + 1) *
    (C (k : ℤ) * X ^ 2 - C ((2 * k - 1 : ℕ) : ℤ) * X + C (k : ℤ)) ^ (2 * k - 1)

theorem main :
    ∀ k : ℕ, 1 ≤ k → (4 * k - 1).Prime →
      (∀ M : Matrix (Fin (4 * k - 1)) (Fin (4 * k - 1)) ℤ[X], IsA (4 * k - 1) M →
        ∃ x0 : ℤ, ∀ x : ℤ, x0 ≤ x → (M.det).eval x ≤ (D k).eval x) ∧
      ∃ c : Fin (4 * k - 1) → ℤ[X], IsA (4 * k - 1) (circ (4 * k - 1) c) ∧
        (circ (4 * k - 1) c).det = D k ∧
        ∀ M : Matrix (Fin (4 * k - 1)) (Fin (4 * k - 1)) ℤ[X], IsA (4 * k - 1) M →
          M.det = D k → ∀ c' : Fin (4 * k - 1) → ℤ[X], IsA (4 * k - 1) (circ (4 * k - 1) c') →
            ((∃ σ τ : Equiv.Perm (Fin (4 * k - 1)), M.submatrix σ τ = circ (4 * k - 1) c') ↔
              (c' = c ∨ c' = fun m => c (-m))) := by
  sorry

end OMA.S_mo_266207
