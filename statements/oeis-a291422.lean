import Mathlib

/-!
# OEIS A291422: amicable pairs whose sum is divisible by 10

Source: https://oeis.org/A291422
Credit: Sudharsan Rajendiran

A291422 lists the amicable pairs (m, n) whose sum m + n is divisible by 10. The entry
conjectures that, as the number of amicable pairs considered tends to infinity, the percentage of
amicable pairs whose sum is divisible by ten tends to 100%.

Conventions: an amicable pair is (m, n) with m < n, s(m) = n and s(n) = m, where s is the sum of
proper divisors; pairs are ordered by their smaller member m. The proportion among the pairs
considered so far is taken over the pairs with smaller member m ≤ x, and the conjecture is that
this proportion tends to 1 as x tends to infinity (the proportion along the first N pairs has the
same limit when there are infinitely many pairs).
-/

namespace OMA.S_oeis_a291422

/-- The sum of the proper divisors of m. -/
def s (m : ℕ) : ℕ :=
  ∑ d ∈ m.properDivisors, d

/-- m is the smaller member of an amicable pair (m, s(m)). -/
def IsAmicableSmall (m : ℕ) : Prop :=
  m < s m ∧ s (s m) = m

instance : DecidablePred IsAmicableSmall := fun m =>
  inferInstanceAs (Decidable (m < s m ∧ s (s m) = m))

theorem main :
    Filter.Tendsto
      (fun x : ℕ =>
        ((((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) /
          (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a291422
