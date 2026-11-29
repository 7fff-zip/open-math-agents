import Mathlib

/-!
# Positivity of q-analogues of central binomial coefficients

Source: https://mathoverflow.net/questions/328013
Credit: Sudharsan Rajendiran

With `[n]_q = 1 + q + ... + q^(n-1)` and the Gaussian binomial coefficients, let
`b(n,k,r,q) = det( q^(r binom(i-j,2)) [2i+k+1]_q / [i+j+k]_q binom(i+j+k, i-j+1)_q )_{i,j=0}^{n-1}`.
It is known that `b(n,k,1,q) = binom(2n+k-1, n)_q`. The question reports that computations suggest
that `b(n,k,0,q)` and `b(n,k,2,q)` also have positive coefficients (as polynomials in `q`) for each
positive integer `k`, and asks for a proof. We state this: for every `n` and every `k ≥ 1`, both
determinants are polynomials in `q` with nonnegative coefficients. (The relation
`b(n,k,2,q) = q^(n(n+k-1)) b(n,k,0,1/q)` mentioned in the question is not part of the statement.)

Conventions: the determinant is computed in `RatFunc ℚ`; `binom(m,2) = m(m-1)/2` for an integer
`m = i - j` (always a nonnegative integer); the Gaussian binomial `binom(N, m)_q` is `0` for `m < 0`
or `m > N`, and is given by the q-Pascal recursion otherwise. Positive coefficients are read as
nonnegative coefficients.
-/

namespace OMA.S_mo_328013

open Polynomial

/-- The q-integer `[n]_q = 1 + q + ... + q^(n-1)`. -/
noncomputable def qint (n : ℕ) : ℚ[X] := ∑ t ∈ Finset.range n, X ^ t

/-- The Gaussian binomial coefficient `binom(n, k)_q` via the q-Pascal recursion. -/
noncomputable def qbinom : ℕ → ℕ → ℚ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbinom n k + X ^ (k + 1) * qbinom n (k + 1)

/-- The Gaussian binomial `binom(n, m)_q` for an integer `m`, zero when `m < 0`. -/
noncomputable def qbinomZ (n : ℕ) (m : ℤ) : ℚ[X] := if m < 0 then 0 else qbinom n m.toNat

/-- The exponent `binom(m, 2) = m (m - 1) / 2` for an integer `m`. -/
def choose2 (m : ℤ) : ℕ := (m * (m - 1) / 2).toNat

/-- The `(i, j)` entry `q^(r binom(i-j,2)) [2i+k+1]_q / [i+j+k]_q binom(i+j+k, i-j+1)_q`. -/
noncomputable def entry (k r i j : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ)
      (X ^ (r * choose2 ((i : ℤ) - j)) * qint (2 * i + k + 1) *
        qbinomZ (i + j + k) ((i : ℤ) - j + 1)) /
    algebraMap ℚ[X] (RatFunc ℚ) (qint (i + j + k))

/-- The determinant `b(n, k, r, q)`. -/
noncomputable def b (n k r : ℕ) : RatFunc ℚ :=
  (Matrix.of fun i j : Fin n => entry k r i j).det

theorem main :
    ∀ n k : ℕ, 1 ≤ k →
      (∃ P : ℚ[X], (∀ t, 0 ≤ P.coeff t) ∧ b n k 0 = algebraMap ℚ[X] (RatFunc ℚ) P) ∧
      (∃ P : ℚ[X], (∀ t, 0 ≤ P.coeff t) ∧ b n k 2 = algebraMap ℚ[X] (RatFunc ℚ) P) := by
  sorry

end OMA.S_mo_328013
