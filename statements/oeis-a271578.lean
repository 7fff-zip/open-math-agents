import Mathlib

/-!
# A271578: magic sums of 4 X 4 magic squares composed of primes

Source: https://oeis.org/A271578
Credit: @max-otc

Claim (conjecture on the OEIS page): every even number greater than 152 is the magic sum of a 4 X 4 magic square composed of primes.
Conventions: a magic square here has 16 pairwise distinct prime entries, and all 4 rows, all 4 columns and both main diagonals sum to the same value s. The data (smallest term 120) is consistent with distinctness being required.
Not stated here: the formula a(n) = A005843(n+65) for n >= 12, which is only a restatement of this conjecture in terms of indices.
-/

namespace OMA.S_oeis_a271578

/-- `s` is the magic sum of a 4 X 4 magic square of pairwise distinct primes. -/
def IsMagicSum (s : ℕ) : Prop :=
  ∃ f : Fin 4 → Fin 4 → ℕ,
    (∀ i j, (f i j).Prime) ∧
    (∀ i j k l, f i j = f k l → i = k ∧ j = l) ∧
    (∀ i, ∑ j, f i j = s) ∧
    (∀ j, ∑ i, f i j = s) ∧
    (∑ i, f i i = s) ∧
    (∑ i, f i i.rev = s)

theorem main : ∀ n : ℕ, Even n → 152 < n → IsMagicSum n := by
  sorry

end OMA.S_oeis_a271578
