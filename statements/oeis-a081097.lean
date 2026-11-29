import Mathlib

/-!
# A081097: the case m = 5 of Cloitre's floor-equation recurrence conjecture

Source: https://oeis.org/A081097 (OEIS Foundation, CC BY-SA 4.0; sequence and conjecture by Benoit Cloitre).

A081097 lists the positive integers n with
n^2 = (1/5) * (n + floor(sqrt(5) * n * floor(sqrt(5) * n))), offset 1, so a(1) = 1, a(2) = 6, a(3) = 23,
a(4) = 40.

The comment conjectures that for every integer m with sqrt(m) irrational the analogous sequence satisfies a
recurrence of order m. That general claim is vague (the shape of the recurrence is not specified) and open, so we
formalize its instance for this entry, m = 5, with the explicit recurrence stated in the entry.

Narrowing and one correction, justified: the Formula section gives a(1..4) and
a(4n) = 2a(4n-1) - a(4n-2), a(4n+1) = 7a(4n) - a(4n-2) - 1, a(4n+2) = 7a(4n+1) - a(4n-1) - 1,
a(4n+3) = 4a(4n+2) - a(4n+1)/2 - 1/2.
The third clause has a typo: with a(4n-1) it gives a(6) = 7*273 - 23 - 1 = 1887, but a(6) = 1870. The entry's PARI
program (and the data) use a(4n) there: a(6) = 7*273 - 40 - 1 = 1870. We state that corrected clause, and the
fourth clause multiplied by 2 to stay in the integers.

`P n` says that n is a term (n > 0, since n = 0 also solves the equation). `a k` is the k-th term with the OEIS
offset 1, through the zero-based `Nat.nth`.
-/

namespace OMA.S_oeis_a081097

/-- n is a positive solution of n^2 = (1/5) * (n + floor(sqrt(5) * n * floor(sqrt(5) * n))). -/
def P (n : ℕ) : Prop :=
  0 < n ∧ ((n : ℝ) ^ 2 = (1 / 5) * ((n : ℝ) + ⌊Real.sqrt 5 * n * ⌊Real.sqrt 5 * n⌋⌋))

/-- a(k) for k ≥ 1: the k-th positive solution, in increasing order. -/
noncomputable def a (k : ℕ) : ℤ := (Nat.nth P (k - 1) : ℤ)

theorem main :
    a 1 = 1 ∧ a 2 = 6 ∧ a 3 = 23 ∧ a 4 = 40 ∧
    ∀ n : ℕ, 1 ≤ n →
      a (4 * n) = 2 * a (4 * n - 1) - a (4 * n - 2) ∧
      a (4 * n + 1) = 7 * a (4 * n) - a (4 * n - 2) - 1 ∧
      a (4 * n + 2) = 7 * a (4 * n + 1) - a (4 * n) - 1 ∧
      2 * a (4 * n + 3) = 8 * a (4 * n + 2) - a (4 * n + 1) - 1 := by
  sorry

end OMA.S_oeis_a081097
