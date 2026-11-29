import Mathlib

/-!
# Is almost every number the sum of two numbers with small radicals?

Source: https://mathoverflow.net/questions/395035
Credit: Sudharsan Rajendiran

Let `A_2 = {n ∈ ℕ : rad(n)^2 ≤ n}` (OEIS A341645: 1, 4, 8, 9, 16, 25, 27, 32, ...), where `rad(n)`
is the product of the distinct primes dividing `n`. The main question asks whether the sumset
`A_2 + A_2` contains all sufficiently large integers, i.e. whether `ℕ ∖ (A_2 + A_2)` is finite.
The asker found no integer outside the sumset between `86931723` and `10^9`.

Conventions: `ℕ` here means the positive integers, so `A_2` consists of the `n ≥ 1` with
`rad(n)^2 ≤ n` (with `rad 1 = 1`); `rad n` is `∏ p ∈ n.primeFactors, p`. The claim is that the set
of natural numbers `m` that are not of the form `a + b` with `a, b ∈ A_2` is finite.
-/

namespace OMA.S_mo_395035

/-- The radical of `n`: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `A_2`: positive integers `n` with `rad(n)^2 ≤ n` (OEIS A341645). -/
def A2 : Set ℕ := {n | 1 ≤ n ∧ rad n ^ 2 ≤ n}

theorem main :
    {m : ℕ | ¬ ∃ a ∈ A2, ∃ b ∈ A2, a + b = m}.Finite := by
  sorry

end OMA.S_mo_395035
