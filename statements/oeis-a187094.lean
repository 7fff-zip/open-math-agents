import Mathlib

/-!
# OEIS A187094: Good primes (version 3)

Source: https://oeis.org/A187094
Credit: Sudharsan Rajendiran

A187094 lists the primes `p` such that `p - 1` has a prime factor between `(log p)^2` and
`2 (log p)^2`. Cheng conjectures that there is a positive constant `lambda` such that the fraction of
primes in the interval `(n - 2 sqrt(n) + 1, n + 2 sqrt(n) + 1)` that are members of this sequence is
greater than `lambda / log log n` for all sufficiently large `n`; the entry adds that, if it exists,
`lambda ≤ (log 2)/2`. We state the conjunction: such a `lambda > 0` exists, and every `lambda` with
this property satisfies `lambda ≤ (log 2)/2`.

Conventions: `log` is the natural logarithm; the bounds on the prime factor are strict, as in the
PARI program (equality is impossible for `p ≥ 2` anyway); `n` ranges over `ℕ` and the fraction is a
quotient in `ℝ` of the number of good primes by the number of primes in the open interval.
-/

namespace OMA.S_oeis_a187094

/-- `p` is a good prime: `p - 1` has a prime factor strictly between `(log p)^2` and `2 (log p)^2`. -/
def Good (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧
    Real.log p ^ 2 < q ∧ (q : ℝ) < 2 * Real.log p ^ 2

open Classical in
/-- The primes in `(n - 2 sqrt(n) + 1, n + 2 sqrt(n) + 1)` (all below `3n + 2`). -/
noncomputable def primesNear (n : ℕ) : Finset ℕ :=
  (Finset.range (3 * n + 2)).filter fun p => p.Prime ∧
    (n : ℝ) - 2 * Real.sqrt n + 1 < p ∧ (p : ℝ) < n + 2 * Real.sqrt n + 1

open Classical in
/-- The fraction of the primes in that interval that are good. -/
noncomputable def frac (n : ℕ) : ℝ :=
  (((primesNear n).filter Good).card : ℝ) / (primesNear n).card

/-- Cheng's property of a constant `lambda`. -/
def ChengBound (lam : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, lam / Real.log (Real.log n) < frac n

theorem main :
    (∃ lam : ℝ, 0 < lam ∧ ChengBound lam) ∧
    (∀ lam : ℝ, 0 < lam → ChengBound lam → lam ≤ Real.log 2 / 2) := by
  sorry

end OMA.S_oeis_a187094
