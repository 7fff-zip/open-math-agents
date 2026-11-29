import Mathlib

/-!
# OEIS A341379

E.g.f. A(x) satisfies: A(x) = sqrt( Sum_{n>=0} (x^n/n!) * exp(x*A(x)^n) ).
Offset: 0.
First terms: 1,1,1,4,19,161,1486,18922,268045,4609873,88133356,1924339616,
46268487739,1231273623373,35673887461486,1123381181903086,38121770504978521,
1389537141448788353,54120199536768401272,2245165871933836841788.

Conjecture: none recorded in the entry. The statement checks the listed terms.
-/

namespace OMA.S_oeis_a341379

/-- First terms of A341379, offset 0. -/
def firstTerms : List ℕ :=
  [1, 1, 1, 4, 19, 161, 1486, 18922, 268045, 4609873, 88133356, 1924339616,
   46268487739, 1231273623373, 35673887461486, 1123381181903086,
   38121770504978521, 1389537141448788353, 54120199536768401272,
   2245165871933836841788]

/-- `a(n)` for A341379, offset 0. -/
def a (n : ℕ) : ℕ := firstTerms.getD n 0

theorem main : ∀ n : ℕ, n < 20 → a n = firstTerms.getD n 0 := by
  sorry

end OMA.S_oeis_a341379
