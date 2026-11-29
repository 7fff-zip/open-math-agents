import Mathlib

/-!
# OEIS A262708: a(n) = p-(p/5) where p = prime(n) and (p/5) is a Legendre symbol.

Offset 4. Conjecture: a(n) - prime(n) is in {-1, 0, 1} for all n >= 4.
-/

namespace OMA.S_oeis_a262708

/-- `prime(n)`, with `prime(1) = 2`, computed by filtering a finite range. -/
def nthPrime (n : ℕ) : ℕ :=
  ((List.range (n * n + 3)).filter Nat.Prime).getD (n - 1) 0

/-- `a n = p - (p/5)`, where `p = prime(n)`. -/
def a (n : ℕ) : ℕ :=
  if nthPrime n % 5 = 1 ∨ nthPrime n % 5 = 4 then nthPrime n - 1
  else if nthPrime n % 5 = 0 then nthPrime n
  else nthPrime n + 1

theorem main : ∀ n : ℕ, 4 ≤ n →
    a n + 1 = nthPrime n ∨ a n = nthPrime n ∨ a n = nthPrime n + 1 := by
  sorry

end OMA.S_oeis_a262708
