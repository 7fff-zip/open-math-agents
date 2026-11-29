import Mathlib

/-!
# OEIS A177800: Record lengths of chains of consecutive odious primes

Source: https://oeis.org/A177800
Credit: Sudharsan Rajendiran

A177800 lists the record lengths of chains of consecutive primes that are all odious (an odd number
of 1s in binary), starting at the primes A177798. The entry contrasts this with the positive
integers, where a run of consecutive odious numbers has length at most 2, and conjectures that over
the primes the length is not bounded. We state: for every `L` there are `L` consecutive primes that
are all odious.

Conventions: the primes are `Nat.nth Nat.Prime i` (indexed from `0`); `p` is odious when the sum
of its binary digits `(Nat.digits 2 p).sum` is odd.
-/

namespace OMA.S_oeis_a177800

/-- `p` is odious: its binary expansion has an odd number of 1s. -/
def Odious (p : ℕ) : Prop := Odd (Nat.digits 2 p).sum

theorem main :
    ∀ L : ℕ, ∃ i : ℕ, ∀ j : ℕ, j < L → Odious (Nat.nth Nat.Prime (i + j)) := by
  sorry

end OMA.S_oeis_a177800
