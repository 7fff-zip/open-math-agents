import Mathlib

/-!
# OEIS A369055: representations of 4n-1 as pq + pr + qr with odd primes p <= q <= r

Source: https://oeis.org/A369055
Credit: Sudharsan Rajendiran

A369055(n) is the number of representations of `4n - 1` as `p*q + p*r + q*r` with three odd primes
`p <= q <= r`. Antti Karttunen (Jan 2024) proposed a Goldbach-3 type conjecture: all numbers of the
form `12m - 1`, with `m` large enough, have at least one such representation. We state exactly this
(the entry's further remark that the bound might be `4224080` is only suggested, so it is not stated).
-/

namespace OMA.S_oeis_a369055

/-- `k` is a sum `p*q + p*r + q*r` with three odd primes `p <= q <= r`. -/
def IsRep (k : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ p ≤ q ∧ q ≤ r ∧
    p * q + p * r + q * r = k

theorem main : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsRep (12 * m - 1) := by
  sorry

end OMA.S_oeis_a369055
