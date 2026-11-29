import Mathlib

/-!
# Irreducibility of x^Q - x - 1 over GF(p), Q = (p^p-1)/(p-1)

Source: https://mathoverflow.net/questions/491716
Credit: @max-otc

Claim: for every prime p, with Q = (p^p - 1)/(p - 1), the polynomial x^Q - x - 1 is irreducible in GF(p)[x].
Conventions: GF(p) is ZMod p; Q is computed in ℕ, where the division is exact.
The question is stated in the direction of a positive answer (irreducible for all primes p).
-/

namespace OMA.S_mo_491716

/-- Q = (p^p - 1)/(p - 1), computed in ℕ (the division is exact). -/
def Q (p : ℕ) : ℕ := (p ^ p - 1) / (p - 1)

theorem main : ∀ p : ℕ, p.Prime →
    Irreducible ((Polynomial.X : Polynomial (ZMod p)) ^ Q p - Polynomial.X - 1) := by
  sorry

end OMA.S_mo_491716
