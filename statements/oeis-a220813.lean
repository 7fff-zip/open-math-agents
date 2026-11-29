import Mathlib

/-!
# Primes whose predecessor factors avoid the prime three

Source: https://oeis.org/A220813
Credit: @stoyanov-x

The set `P3` is generated from `2`: a prime `p != 3` belongs to `P3` exactly
when every prime divisor of `p - 1` belongs to `P3`. These are also the primes
whose Pratt tree has no node labelled `3`. The source conjectures that `P3` is
infinite.
-/

namespace OMA.S_oeis_a220813

/-- Membership in the recursively generated set `P3`. Since every required
prime divisor of `p - 1` is smaller than `p`, this inductive generation gives
the unique maximal set described by the recursive condition. -/
inductive InP3 : ℕ → Prop where
  | two : InP3 2
  | prime {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3)
      (hpred : ∀ q : ℕ, q.Prime → q ∣ p - 1 → InP3 q) : InP3 p

/-- **OEIS A220813 conjecture.** The set `P3` is infinite. -/
theorem main : Set.Infinite {p : ℕ | InP3 p} := by
  sorry

end OMA.S_oeis_a220813
