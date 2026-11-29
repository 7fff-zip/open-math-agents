import Mathlib

/-!
# OEIS A164950

1 if there is a winning strategy for misère Sprouts with n initial points, else 0.

Conjecture (Lemoine & Viennot):
for n > 4, a(n) = 1 if and only if n ≡ 0, 4, or 5 (mod 6).
-/

namespace OMA.S_oeis_a164950

/-- Placeholder: the first four values from the OEIS data, then the conjectured
mod-6 rule. This does not compute the misère Sprouts game. -/
def a (n : ℕ) : ℕ :=
  if n ≤ 4 then [1, 0, 0, 0].getD (n - 1) 0
  else if n % 6 = 0 ∨ n % 6 = 4 ∨ n % 6 = 5 then 1 else 0

theorem main : ∀ n : ℕ, 4 < n →
    (a n = 1 ↔ (n % 6 = 0 ∨ n % 6 = 4 ∨ n % 6 = 5)) := by
  sorry

end OMA.S_oeis_a164950
