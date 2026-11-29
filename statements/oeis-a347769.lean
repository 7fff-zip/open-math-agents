import Mathlib

/-!
# OEIS A347769: an aliquot-chain permutation and the Catalan-Dickson conjecture

Source: https://oeis.org/A347769
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(0) = 0`, `a(1) = 1`; for `n > 1`, `a(n) = A001065(a(n-1)) = sigma(a(n-1)) - a(n-1)` (the sum
of aliquot parts of `a(n-1)`) if this is not yet in the sequence; otherwise `a(n)` is the
smallest number missing from the sequence. Data: `0, 1, 2, …, 12, 16, 15, 13, 14, 17, …`.
The entry states: this sequence is a permutation of the nonnegative integers iff Catalan's
aliquot sequence conjecture (the Catalan-Dickson conjecture) is true.

Conventions:
* `aliquot m = ∑ d ∈ m.properDivisors, d` is A001065 (`sigma(m) - m` for `m ≥ 1`, and
  `aliquot 0 = 0`, matching A001065(0) = 0).
* "Not yet in the sequence" at step `n` means: different from `a 0, …, a (n-1)`; "the smallest
  number missing" is the least `m` with `a j ≠ m` for all `j < n`. The recursion is stated
  relationally; it determines `a` uniquely.
* The Catalan-Dickson conjecture: every aliquot sequence `n, s(n), s(s(n)), …` either reaches
  `0` or becomes periodic; equivalently (since the orbit then takes finitely many values), every
  aliquot sequence is bounded. The bounded form is used here.
* "A permutation of the nonnegative integers" means `a : ℕ → ℕ` is a bijection.
-/

namespace OMA.S_oeis_a347769

/-- A001065: the sum of the aliquot parts (proper divisors) of `m`. -/
def aliquot (m : ℕ) : ℕ :=
  ∑ d ∈ m.properDivisors, d

/-- `a` satisfies the defining rule of A347769. -/
def IsA347769 (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
      ((∀ j < n, a j ≠ aliquot (a (n - 1))) → a n = aliquot (a (n - 1))) ∧
      ((∃ j < n, a j = aliquot (a (n - 1))) → IsLeast {m : ℕ | ∀ j < n, a j ≠ m} (a n))

/-- The Catalan-Dickson conjecture: every aliquot sequence is bounded. -/
def CatalanDickson : Prop :=
  ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, aliquot^[k] n ≤ B

/-- A347769 is a permutation of the nonnegative integers iff the Catalan-Dickson
conjecture holds. -/
theorem main : ∀ a : ℕ → ℕ, IsA347769 a → (Function.Bijective a ↔ CatalanDickson) := by
  sorry

end OMA.S_oeis_a347769
