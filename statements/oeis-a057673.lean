import Mathlib

/-!
# A057673: Smallest prime p such that |2^n - p| is a prime.

Source: https://oeis.org/A057673
Credit: @sobrien032

Definition (Labos Elemer, 2000, with the offset corrected by M. F. Hasler in 2011).
The offset is 0, as recorded in `%O 0,1`. For each natural number `n`, `a(n)` is
the least prime `p` for which `|2^n - p|` is prime. Primality is `Nat.Prime` and
`Nat.dist (2^n) p` is the natural number equal to that absolute difference.
The Lean function `a` returns `some p` for the least qualifying prime and `none`
when there is no such prime. The entry assigns no numeric value in that case.

The conjecture (M. F. Hasler, 2011):
"The absolute value is relevant only for first two terms, 2^0-a(0) = 1-3 = -2,
2^1-a(1) = 2-5 = -3. According to Goldbach's conjecture, every even number > 2
is the sum of two primes, which implies that for all further terms, a(n) < 2^n."

The signed equalities at indices 0 and 1 are expressed by `a 0 = some 3` and
`a 1 = some 5`. The last sentence gives the scope of the assertion for all
indices `n ≥ 2`. Under binary Goldbach, the least qualifying prime exists and
is strictly below `2^n`. Goldbach is stated over all even natural numbers
greater than 2, and its two primes may be equal. The entry has no other conjecture.
-/

namespace OMA.S_oeis_a057673

/-- A prime that gives a prime absolute difference from `2^n`. -/
def Qualifies (n p : ℕ) : Prop :=
  p.Prime ∧ (Nat.dist (2 ^ n) p).Prime

open Classical in
/-- The least qualifying prime at index `n`, when it exists. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if h : ∃ p, Qualifies n p then some (Nat.find h) else none

/-- Binary Goldbach on all even natural numbers greater than 2. -/
def Goldbach : Prop :=
  ∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

theorem main :
    a 0 = some 3 ∧ a 1 = some 5 ∧
      (Goldbach → ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, a n = some p ∧ p < 2 ^ n) := by
  sorry

end OMA.S_oeis_a057673
