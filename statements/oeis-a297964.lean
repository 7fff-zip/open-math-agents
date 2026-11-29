import Mathlib

/-!
# OEIS A297964: a(n) = A296220(n) - 4n

Source: https://oeis.org/A297964
Credit: Sudharsan Rajendiran

A296220 (offset 0) is the solution `a` of the complementary equation
`a(n) = a(0) b(n-1) + a(1) b(n-2)` (for `n ≥ 2`), where `a(0) = 1`, `a(1) = 2`, `b(0) = 3`, and
`a`, `b` are increasing complementary sequences (together they partition the positive integers);
these conditions determine `a` and `b` uniquely. A297964(n) = A296220(n) - 4n (offset 0). Clark
Kimberling conjectures that every integer appears infinitely many times in A297964, and that
`-2 < A297964(n) - A297964(n-1) < 2` for `n > 2`. We state both.

Conventions: the pair `(a, b)` is taken as a hypothesis `IsSol a b`: both strictly increasing,
with disjoint ranges whose union is the set of positive integers, the three initial values, and
the recurrence for all `n ≥ 2`. The difference sequence is `d n = a n - 4 n` in `ℤ`.
-/

namespace OMA.S_oeis_a297964

/-- `a` = A296220 and `b` its complement, characterized by the complementary equation. -/
def IsSol (a b : ℕ → ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧ Disjoint (Set.range a) (Set.range b) ∧
    Set.range a ∪ Set.range b = {m : ℕ | 1 ≤ m} ∧
    a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧
    ∀ n : ℕ, 2 ≤ n → a n = a 0 * b (n - 1) + a 1 * b (n - 2)

/-- A297964(n) = A296220(n) - 4n. -/
def d (a : ℕ → ℕ) (n : ℕ) : ℤ := (a n : ℤ) - 4 * n

theorem main :
    ∀ a b : ℕ → ℕ, IsSol a b →
      (∀ z : ℤ, Set.Infinite {n : ℕ | d a n = z}) ∧
      (∀ n : ℕ, 2 < n → -2 < d a n - d a (n - 1) ∧ d a n - d a (n - 1) < 2) := by
  sorry

end OMA.S_oeis_a297964
