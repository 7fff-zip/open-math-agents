import FormalConjectures.OEIS.«945»

/-!
# OeisA945.every_prime_occurs: split off the primes up to 7

The Euclid–Mullin sequence starts 2, 3, 7, 43, 13, 53, 5, so the primes 2, 3, 5, 7 occur
(as a(1), a(2), a(7), a(3)). H1 records these, H2 is the open part, primes p > 7.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA945_every_prime_occurs_R1

/-- The primes p ≤ 7 occur. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 7 → ∃ n ≥ 1, OeisA945.a n = p

/-- The open part: the primes p > 7 occur. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∃ n ≥ 1, OeisA945.a n = p

theorem main : H1 → H2 → type_of% @OeisA945.every_prime_occurs := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge 7 p with h | h
  · exact h2 p hp h
  · exact h1 p hp h

end OMA.R_OeisA945_every_prime_occurs_R1
