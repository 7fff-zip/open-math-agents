import Mathlib

/-!
# A328196: First differences of A328190.

Source: https://oeis.org/A328196 (and https://oeis.org/A328190)

A328190 (Peter Kagey, Oct 06 2019), offset 1: lexicographically earliest infinite sequence
of distinct positive integers such that the sequence and its first differences have no
values in common. It begins 1, 3, 7, 5, 11, 8, 17, 10, 22, 13, 27, ...
A328196, offset 1: a(n) = A328190(n+1) - A328190(n). It begins 2, 4, -2, 6, -3, 9, -7, ...

Conjecture (from the entry, N. J. A. Sloane, Nov 05 2019):
a(4t) = 5t+1(+1 if binary expansion of t ends in odd number of 0's) for t >= 1,
a(4t+1) = -(5t-2(+1 if binary expansion of t ends in odd number of 0's)) for t >= 1,
a(4t+2) = 5t+4 for t >= 0,
a(4t+3) = -(5t+2) for t >= 0.

Formalization notes.
* A sequence is a function `f : ℕ → ℤ` read at indices n >= 1 (the value at 0 is ignored).
* Admissible sequences (`Admissible`): all terms are positive; the terms are pairwise
  distinct; the first differences f(n+1) - f(n) (n >= 1) are pairwise distinct; and no term
  equals a first difference. The distinctness of the first differences is part of the
  definition as it is used for the data of A328190: with only the terms required distinct,
  the earliest sequence would begin 1, 3, 5 (the difference 2 repeats but is not a term),
  whereas the entry has a(3) = 7. With this definition the earliest sequence reproduces
  all listed terms of A328190 and A328196 (checked for the first 20000 terms).
* `LexLt g f`: g is lexicographically smaller than f (they agree before some index n >= 1
  and g(n) < f(n)). A328190 is an admissible f such that no admissible g is
  lexicographically smaller (`IsA328190`); such an f is unique on indices n >= 1.
* The statement asserts that such a sequence exists and that for every such f the first
  differences d(n) = f(n+1) - f(n) satisfy the four formulas, with the offsets and ranges
  of t exactly as in the entry.
* The binary expansion of t >= 1 ends in exactly v zeros where v is the 2-adic valuation of
  t, so the condition reads Odd (padicValNat 2 t).
-/

namespace OMA.S_oeis_a328196

/-- Positive, distinct terms; distinct first differences; no term is a first difference. -/
def Admissible (f : ℕ → ℤ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m = f n → m = n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f (m + 1) - f m = f (n + 1) - f n → m = n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m ≠ f (n + 1) - f n)

/-- `g` is lexicographically smaller than `f` (indices from 1). -/
def LexLt (g f : ℕ → ℤ) : Prop :=
  ∃ n, 1 ≤ n ∧ (∀ k, 1 ≤ k → k < n → g k = f k) ∧ g n < f n

/-- `f` is the lexicographically earliest admissible sequence, i.e. A328190. -/
def IsA328190 (f : ℕ → ℤ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ¬ LexLt g f

/-- The correction term: 1 if the binary expansion of t ends in an odd number of zeros. -/
def oddZeros (t : ℕ) : ℤ := if Odd (padicValNat 2 t) then 1 else 0

theorem main :
    (∃ f, IsA328190 f) ∧
    ∀ f, IsA328190 f →
      (∀ t : ℕ, 1 ≤ t → f (4 * t + 1) - f (4 * t) = 5 * t + 1 + oddZeros t) ∧
      (∀ t : ℕ, 1 ≤ t → f (4 * t + 2) - f (4 * t + 1) = -(5 * t - 2 + oddZeros t)) ∧
      (∀ t : ℕ, f (4 * t + 3) - f (4 * t + 2) = 5 * t + 4) ∧
      (∀ t : ℕ, f (4 * t + 4) - f (4 * t + 3) = -(5 * t + 2)) := by
  sorry

end OMA.S_oeis_a328196
