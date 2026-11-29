import Mathlib

/-!
# A086922: idempotent (0,1) matrices, counted by number of ones

Source: https://oeis.org/A086922 (Number of idempotent n X n (0,1) matrices over the reals),
comment of Torlach Rush, Jun 18 2020. Credit: @mjkang-estrella

The comment lets `m(n,k)` be the number of idempotent `n X n` (0,1) matrices with exactly `k`
entries equal to 1 and states the table

* `m(n,0) = 1`,
* `m(n,1) = n`,
* `m(n,2) = A028895(n - 1)`,
* `m(n,3) = 19 * A000292(n - 2)`,
* `m(n,4) = ((n - 3) (n - 2) (n - 1) (35 n - 124))/8`,
* `m(n,5) = ((n - 4) (n - 3) (n - 2) (n - 1) (631 n - 2675))/120`.

`main` is the conjunction of these six rows for every `n >= 1`.

Encoding.
* A (0,1) matrix is given by a Boolean array `A : Fin n → Fin n → Bool`; `toMatrix A` is the
  real matrix with entry 1 where `A` is `true` and 0 elsewhere. This is a bijection between
  Boolean arrays and real `n X n` matrices with all entries in `{0, 1}`.
* Idempotent over the reals: `toMatrix A * toMatrix A = toMatrix A`, the product taken in `ℝ`.
* `ones A` is the number of positions `(i, j)` with entry 1.
* `m n k` is the number of such idempotent matrices with `ones A = k` (a `Nat.card` of a
  subtype of the finite type of Boolean arrays). Summing `m n k` over `k` gives the listed terms
  1, 2, 8, 50, 452 of A086922 for `n = 0, ..., 4` (checked by a direct enumeration).
* A028895 is `5` times the triangular numbers, `A028895(j) = 5 j (j + 1) / 2`, so
  `A028895(n - 1) = 5 (n - 1) n / 2`; A000292 are the tetrahedral numbers,
  `A000292(j) = j (j + 1) (j + 2) / 6`, so `A000292(n - 2) = (n - 2) (n - 1) n / 6`.
* All right-hand sides are evaluated in `ℚ`, so the divisions by 2, 6, 8 and 120 are exact and
  no truncation is involved.
-/

namespace OMA.S_oeis_a086922

/-- The real `n X n` matrix with entries in `{0, 1}` described by the Boolean array `A`. -/
noncomputable def toMatrix {n : ℕ} (A : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if A i j then 1 else 0

/-- The number of entries of `A` equal to 1. -/
def ones {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true).card

/-- `m(n,k)`: the number of idempotent `n X n` (0,1) matrices over the reals with exactly `k`
entries equal to 1. -/
noncomputable def m (n k : ℕ) : ℕ :=
  Nat.card {A : Fin n → Fin n → Bool // ones A = k ∧ toMatrix A * toMatrix A = toMatrix A}

/-- Torlach Rush's table for `m(n,k)`, `k = 0, ..., 5`, for every `n >= 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (m n 0 : ℚ) = 1 ∧
    (m n 1 : ℚ) = n ∧
    (m n 2 : ℚ) = 5 * ((n : ℚ) - 1) * n / 2 ∧
    (m n 3 : ℚ) = 19 * (((n : ℚ) - 2) * ((n : ℚ) - 1) * n / 6) ∧
    (m n 4 : ℚ) = ((n : ℚ) - 3) * ((n : ℚ) - 2) * ((n : ℚ) - 1) * (35 * n - 124) / 8 ∧
    (m n 5 : ℚ) =
      ((n : ℚ) - 4) * ((n : ℚ) - 3) * ((n : ℚ) - 2) * ((n : ℚ) - 1) * (631 * n - 2675) / 120 := by
  sorry

end OMA.S_oeis_a086922
