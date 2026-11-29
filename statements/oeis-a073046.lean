import Mathlib

/-!
# A073046: Write 2*n = p + q (p, q prime), p*q minimal; then a(n) = p*q.

Source: https://oeis.org/A073046
Credit: @sobrien032

Conjecture (David James Sycamore, January 8, 2019):
"Assuming Goldbach's conjecture, a(n) exists for all n >= 2."

Goldbach's conjecture is the strong (binary) form. Every even natural number greater than 2
is the sum of two primes. Primes are natural-number primes in the sense of `Nat.Prime`,
and the two primes may be equal.

The OEIS offset is `2,1`. The sequence starts at `n = 2`, and its first term has absolute
value greater than 1. For each index `n`, `candidateProducts n` consists of the products
`p * q` of prime pairs with `p + q = 2 * n`. `IsTerm n m` means that `m` is a member of
this set and is at most every other member. This represents the value `a(n)` by a relation
that has a value precisely when a least product exists. For example, `a(2) = 4` comes from
`2 + 2`, and `a(13) = 69` comes from `3 + 23`.

The entry also records the separate comparison `a(n) = A288814(2*n)` for sequence indices
other than 3. The theorem states the quoted conditional existence claim.
-/

namespace OMA.S_oeis_a073046

/-- The strong Goldbach conjecture for even natural numbers greater than 2. -/
def Goldbach : Prop :=
  ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- The products of all two-prime representations of `2 * n`. -/
def candidateProducts (n : ℕ) : Set ℕ :=
  {m | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ m = p * q}

/-- A073046 has value `m` at `n` when `m` is the least eligible product. -/
def IsTerm (n m : ℕ) : Prop :=
  IsLeast (candidateProducts n) m

/-- Under Goldbach's conjecture, A073046 has a value at every index from 2 onward. -/
theorem main : Goldbach → ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, IsTerm n m := by
  sorry

end OMA.S_oeis_a073046
