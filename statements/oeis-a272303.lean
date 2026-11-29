import Mathlib

/-!
# A272303: magic sums of 4 X 4 semimagic squares composed of primes

Source: https://oeis.org/A272303
Credit: @max-otc

Claim: every even number greater than 134 is the magic sum of a 4 X 4 semimagic square of primes.
Conventions: semimagic means all 4 row sums and all 4 column sums equal n (diagonals are not constrained).
The 16 entries are pairwise distinct primes. The data starts at 114, so repeated primes cannot be allowed (all 2s would give 8).
Not stated here: the consequence a(n) = A005843(n+61) for n >= 7, which only restates the conjecture.
-/

namespace OMA.S_oeis_a272303

/-- `n` is the magic sum of a 4x4 semimagic square of distinct primes. -/
def IsMagicSum (n : ℕ) : Prop :=
  ∃ f : Fin 4 → Fin 4 → ℕ,
    (∀ i j, (f i j).Prime) ∧
    (∀ i j k l, f i j = f k l → i = k ∧ j = l) ∧
    (∀ i, ∑ j, f i j = n) ∧
    (∀ j, ∑ i, f i j = n)

theorem main : ∀ n : ℕ, Even n → 134 < n → IsMagicSum n := by
  sorry

end OMA.S_oeis_a272303
