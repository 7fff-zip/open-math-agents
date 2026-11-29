import Mathlib

/-!
# OEIS A388654: elements of bad intervals

Source: https://oeis.org/A388654
Credit: Sudharsan Rajendiran

An interval `[u, v]` of natural numbers (`1 <= u <= v`, single-element intervals allowed) is called
bad (by Erdős and Graham) if the product `u (u+1) ... v` is divisible by the square of its largest
prime factor. A388654 lists the natural numbers lying in at least one bad interval; it contains
A070003, the numbers divisible by the square of their largest prime factor. Erdős and Graham
conjectured that the two sequences have the same asymptotic growth (Erdős problem #380): the number
of terms of A388654 up to `x` is asymptotic to the number of terms of A070003 up to `x`.

Conventions: the largest prime factor of `m` is `m.primeFactors.sup id` (this is `0` for `m = 1`, so
`[1, 1]` is not bad, matching the data). The counting functions are taken over the naturals `x` and
compared with `Asymptotics.IsEquivalent` as `x -> infinity`.
-/

namespace OMA.S_oeis_a388654

/-- The largest prime factor of `m` (`0` if `m <= 1`). -/
def lpf (m : ℕ) : ℕ :=
  m.primeFactors.sup id

/-- The interval `[u, v]` is bad: the product of its elements is divisible by the square of the
largest prime factor of that product. -/
def Bad (u v : ℕ) : Prop :=
  1 ≤ u ∧ u ≤ v ∧ lpf (∏ k ∈ Finset.Icc u v, k) ^ 2 ∣ ∏ k ∈ Finset.Icc u v, k

/-- Membership in A388654: `n` lies in some bad interval. -/
def InBad (n : ℕ) : Prop :=
  ∃ u v, u ≤ n ∧ n ≤ v ∧ Bad u v

/-- Membership in A070003: `n` is divisible by the square of its largest prime factor. -/
def IsA070003 (n : ℕ) : Prop :=
  1 ≤ n ∧ lpf n ^ 2 ∣ n

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℕ => (Set.ncard {n : ℕ | n ≤ x ∧ InBad n} : ℝ))
      (fun x : ℕ => (Set.ncard {n : ℕ | n ≤ x ∧ IsA070003 n} : ℝ)) := by
  sorry

end OMA.S_oeis_a388654
