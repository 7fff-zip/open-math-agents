import Mathlib

/-!
# A033631: numbers k such that sigma(phi(k)) = sigma(k)

Source: https://oeis.org/A033631
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` such that `sigma(phi(k)) = sigma(k)`,
where `sigma` is the sum-of-divisors function and `phi` the Euler
totient.

Conjecture (verbatim in the entry): "There is another class of
[conjecturally] infinite subsets connected to A005385 (safe primes).
Examples: Let s,t be safe primes, s<>t, then 3^2*5*251*s, 2^2*61*71*s,
2*61*s*t and 2*19*311*s are in this sequence. So is 3*s*A108510(m)."
Each listed product has `sigma(phi(...)) = sigma(...)` by a direct
multiplicativity computation, so the conjectural content is the
existence of infinitely many safe primes; `main` states that.

## Encoding

* A safe prime is a prime `p` such that `(p - 1) / 2` is prime (the
  corresponding Sophie Germain prime). `(p - 1) / 2` is natural
  division, exact for odd `p`; for `p = 2` the value `0` is not prime.
-/

namespace OMA.S_oeis_a033631

/-- The conjecture underlying the "[conjecturally] infinite subsets"
of A033631 built from safe primes (A005385): there are infinitely
many safe primes. -/
theorem main :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2)}.Infinite := by
  sorry

end OMA.S_oeis_a033631
