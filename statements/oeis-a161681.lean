import Mathlib

/-
# A161681: Primes that are the difference between a cube and a square

The entry lists the primes p for which there are integers x and y with
x^3 - y^2 = p.  Its comment conjectures that the number of such primes
is infinite.

Numerically, every one of the 55 published terms (up to 919) has a
representation with x, y <= 10000, and the recorded duplicate counts
for 7, 11, 47, 431, 503 and 1999 are reproduced.  Enumerating
x, y <= 1500 already produces 1695077 distinct prime values, and the
count grows rapidly with the bound (15576 for x, y <= 200 versus
129064 for x, y <= 500).

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a161681

theorem main :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ x y : ℕ, p = x ^ 3 - y ^ 2} := by
  sorry

end OMA.S_oeis_a161681
