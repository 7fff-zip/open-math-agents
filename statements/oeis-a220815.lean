import Mathlib

/-!
# Primes whose predecessor factors avoid the prime seven

Source: https://oeis.org/A220815
Credit: @stoyanov-x

The set `P7` contains the primes below `7`, omits `7`, and contains a prime
`p > 7` exactly when every prime divisor of `p - 1` is in `P7`. These are also
the primes whose Pratt tree has no node labelled `7`. The source conjectures
that `P7` is infinite.
-/

namespace OMA.S_oeis_a220815

/-- Membership in the recursively generated set `P7`. -/
inductive InP7 : ℕ → Prop where
  | small {p : ℕ} (hp : p.Prime) (h7 : p ≠ 7) (hsmall : p < 7) : InP7 p
  | large {p : ℕ} (hp : p.Prime) (h7 : p ≠ 7) (hlarge : 7 < p)
      (hpred : ∀ q : ℕ, q.Prime → q ∣ p - 1 → InP7 q) : InP7 p

/-- **OEIS A220815 conjecture.** The set `P7` is infinite. -/
theorem main : Set.Infinite {p : ℕ | InP7 p} := by
  sorry

end OMA.S_oeis_a220815
