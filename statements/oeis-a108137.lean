import Mathlib

/-!
# OEIS A108137: primes p such that p + 6^k is composite for all k ≥ 0

Source: https://oeis.org/A108137
Credit: Sudharsan Rajendiran

A108137 lists the primes `p` such that `p + 6^k` is composite for all `k ≥ 0`. N. J. A. Sloane
(Jun 2005) remarks that the PARI program only suggests these values, so they are conjectural.
We state that the listed data are correct: the primes `p ≤ 929` such that `p + 6^k` is not prime
for every `k ≥ 0` are exactly the 39 listed terms.

Conventions: since `p + 6^k ≥ 3`, composite is the same as not prime.
-/

namespace OMA.S_oeis_a108137

/-- `p` is a prime with `p + 6^k` composite (not prime) for all `k ≥ 0`. -/
def Defiant (p : ℕ) : Prop := p.Prime ∧ ∀ k : ℕ, ¬ (p + 6 ^ k).Prime

/-- The listed terms of A108137. -/
def data : List ℕ :=
  [3, 19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419,
    439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929]

theorem main : ∀ p : ℕ, p ≤ 929 → (Defiant p ↔ p ∈ data) := by
  sorry

end OMA.S_oeis_a108137
