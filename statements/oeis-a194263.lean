import Mathlib

/-!
# A194263: numbers occurring more than once in A193873

Source: https://oeis.org/A194263 (Omar E. Pol, Sep 02 2011; formula section comment by Robert Price, Mar 17 2020)

A193873(n) is the smallest product of three distinct primes of the form n*k+1, and A194263 lists the
numbers that occur more than once in A193873, in order of appearance. The formula section states:
It appears that a(n) = A193873(2*n+1). Robert Price adds that this only holds for n < 62.

Formalization notes:
* `A n` is A193873(n): the infimum of all products p*q*r of primes p < q < r of the form n*k+1
  (listing the three distinct primes in increasing order loses nothing).
* `IsFirstRepeat j` says that the index j is at least 1, that the value A193873(j) occurs again at a
  later index, and that it does not occur at an earlier index (at least 1). So j is the index where a
  repeated value first appears. Order of appearance is order of first appearance, as in the b-file of
  Robert Price (for example a(62) = 620378449 = A193873(124)).
* `a n = A (Nat.nth IsFirstRepeat (n - 1))` is A194263(n), with offset 1.
* `main` is the conjecture a(n) = A193873(2*n+1) for all n at least 1.
-/

namespace OMA.S_oeis_a194263

/-- A193873(n): the smallest product of three distinct primes of the form n*k+1. -/
noncomputable def A (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
    (∃ k, p = n * k + 1) ∧ (∃ k, q = n * k + 1) ∧ (∃ k, r = n * k + 1) ∧ m = p * q * r}

/-- The index `j` is the first occurrence of a value of A193873 that occurs more than once. -/
def IsFirstRepeat (j : ℕ) : Prop :=
  0 < j ∧ (∃ i, j < i ∧ A i = A j) ∧ ∀ i, 0 < i → i < j → A i ≠ A j

/-- A194263(n), offset 1: the n-th repeated value of A193873, in order of first appearance. -/
noncomputable def a (n : ℕ) : ℕ := A (Nat.nth IsFirstRepeat (n - 1))

/-- The conjecture from the OEIS formula section: a(n) = A193873(2*n+1). -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = A (2 * n + 1) := by
  sorry

end OMA.S_oeis_a194263
