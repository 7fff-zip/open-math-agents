import Mathlib

/-!
# OEIS A285770: Zeros of a Lemoine-Levy type prime index sequence

Source: https://oeis.org/A285770
Credit: Sudharsan Rajendiran

Let `q_1 < q_2 < ...` be the primes not dividing `2n+1` such that `2n - q_i + 1` is twice a prime.
A285770(n) (offset 1) is the smallest `i` such that `2n + 2q_i + 1` is prime, or 0 if there is no
such `i`. The positions of zeros are `{1, 2, 5, 29, 75}` up to 100000 (Peter J. C. Moses), with no
others up to `5*10^6` (Michel Marcus). The entry conjectures that the set of `n` with `a(n) = 0`
is finite; this is what we state.

Conventions: `a(n) = 0` holds exactly when no admissible prime `q` (prime, not dividing `2n+1`, with
`2n + 1 = q + 2p` for some prime `p`) makes `2n + 2q + 1` prime, so we state the finiteness of the
set of `n ≥ 1` with this property. It reproduces the zero positions `1, 2, 5, 29, 75` below 3000
(checked numerically).
-/

namespace OMA.S_oeis_a285770

/-- `q` is admissible for `n`: a prime not dividing `2n+1` with `2n - q + 1` twice a prime. -/
def Admissible (n q : ℕ) : Prop :=
  q.Prime ∧ ¬ q ∣ 2 * n + 1 ∧ ∃ p : ℕ, p.Prime ∧ 2 * n + 1 = q + 2 * p

/-- `A285770(n) = 0`: no admissible prime `q` makes `2n + 2q + 1` prime. -/
def IsZero (n : ℕ) : Prop :=
  ∀ q : ℕ, Admissible n q → ¬ (2 * n + 2 * q + 1).Prime

theorem main : Set.Finite {n : ℕ | 1 ≤ n ∧ IsZero n} := by
  sorry

end OMA.S_oeis_a285770
