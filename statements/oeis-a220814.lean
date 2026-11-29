import Mathlib

/-!
# Primes whose predecessor factors avoid the prime five

Source: https://oeis.org/A220814
Credit: @stoyanov-x

The set `P5` contains the primes below `5`, omits `5`, and contains a prime
`p > 5` exactly when every prime divisor of `p - 1` is in `P5`. These are also
the primes whose Pratt tree has no node labelled `5`. The source conjectures
that `P5` is infinite.
-/

namespace OMA.S_oeis_a220814

/-- Membership in the recursively generated set `P5`. -/
inductive InP5 : ℕ → Prop where
  | small {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hsmall : p < 5) : InP5 p
  | large {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hlarge : 5 < p)
      (hpred : ∀ q : ℕ, q.Prime → q ∣ p - 1 → InP5 q) : InP5 p

/-- **OEIS A220814 conjecture.** The set `P5` is infinite. -/
theorem main : Set.Infinite {p : ℕ | InP5 p} := by
  sorry

end OMA.S_oeis_a220814
