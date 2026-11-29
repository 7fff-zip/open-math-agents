import Mathlib

/-!
# A160266: existence of a(n) (equivalent to the Collatz conjecture)

Source: https://oeis.org/A160266
Credit: @max-otc

Claim: for every n ≥ 1 there is a k with A006694((f^k(2n+1)-1)/2) < A006694(n), where f is the
odd-part Collatz map f(2n+1) = (3n+2)/A006519(3n+2) (A159885), so a(n) is finite.
Conventions: A006694(n) is the number of orbits of x ↦ 2x on the nonzero residues mod 2n+1 (so
A006694(0) = 0), counted via the least element of each orbit. f m is the odd part of 3m+1, which
agrees with the definition for odd m = 2n+1. k ranges over ℕ (k = 0 never works, as it gives equality).
Not stated here: the remark that this is equivalent to the Collatz 3n+1 conjecture.
-/

namespace OMA.S_oeis_a160266

/-- A006694(n): number of cyclotomic cosets of 2 mod 2n+1 on nonzero residues,
counted by the minimal element of each orbit. -/
def cosets (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1)).filter
    (fun r => 0 < r ∧ ∀ j < 2 * n + 1, r ≤ (2 ^ j * r) % (2 * n + 1))).card

/-- Odd part of 3m+1; on odd m = 2n+1 this is (3n+2)/A006519(3n+2). -/
def f (m : ℕ) : ℕ := (3 * m + 1) / 2 ^ (padicValNat 2 (3 * m + 1))

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, cosets ((f^[k] (2 * n + 1) - 1) / 2) < cosets n := by
  sorry

end OMA.S_oeis_a160266
