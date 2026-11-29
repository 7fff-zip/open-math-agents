import Mathlib

/-!
# OEIS A256918: gcds of adjacent terms of A257218

Source: https://oeis.org/A256918
Credit: Sudharsan Rajendiran

A257218 is the lexicographically earliest sequence of distinct positive integers such that
`gcd(a(n), a(n-1))` takes no value more than twice; A256918(n) = gcd(A257218(n), A257218(n+1))
(offset 1). Each term of A256918 occurs at most twice, and it is a plausible conjecture (OEIS
comment, Reinhard Zumkeller) that every term occurs exactly twice. We state: every value taken by
A256918 is taken at least twice (at most twice holds by construction).

Conventions: A257218 is characterized greedily (which gives the lexicographically earliest
sequence): `s 1 = 1`, and for `n >= 2`, `s n` is the least positive integer not among
`s 1, ..., s (n-1)` whose gcd with `s (n-1)` occurs fewer than two times among the gcds
`gcd(s (i-1), s i)` for `2 <= i <= n-1`. The theorem is stated for every `s : ℕ → ℕ` with this
characterization (such `s` is unique); the value `s 0` is irrelevant.
-/

namespace OMA.S_oeis_a256918

/-- The number of `i` with `2 <= i <= n-1` and `gcd(s (i-1), s i) = g`. -/
def gcdCount (s : ℕ → ℕ) (n g : ℕ) : ℕ :=
  ((Finset.Icc 2 (n - 1)).filter fun i => Nat.gcd (s (i - 1)) (s i) = g).card

/-- `y` is an admissible choice for `s n` given `s 1, ..., s (n-1)`. -/
def Admissible (s : ℕ → ℕ) (n y : ℕ) : Prop :=
  0 < y ∧ (∀ i ∈ Finset.Icc 1 (n - 1), s i ≠ y) ∧ gcdCount s n (Nat.gcd (s (n - 1)) y) < 2

/-- `s` is A257218 (on indices `n >= 1`): the greedy lexicographically earliest sequence. -/
def IsA257218 (s : ℕ → ℕ) : Prop :=
  s 1 = 1 ∧ ∀ n, 2 ≤ n → IsLeast {y | Admissible s n y} (s n)

/-- A256918(n) = gcd(A257218(n), A257218(n+1)). -/
def g (s : ℕ → ℕ) (n : ℕ) : ℕ := Nat.gcd (s n) (s (n + 1))

theorem main : ∀ s : ℕ → ℕ, IsA257218 s →
    ∀ n, 1 ≤ n → ∃ m, 1 ≤ m ∧ m ≠ n ∧ g s m = g s n := by
  sorry

end OMA.S_oeis_a256918
