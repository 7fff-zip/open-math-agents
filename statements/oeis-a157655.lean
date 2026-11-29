import Mathlib

/-!
# OEIS A157655: zeroless primes whose next prime is p + (digit sum) + (digit product)

Source: https://oeis.org/A157655
Credit: Sudharsan Rajendiran

A157655 lists the zeroless primes p such that the next prime after p can be obtained from p by
adding the sum and the product of the decimal digits of p. The OEIS entry remarks that one could
conjecture that the digit 1 must always appear in the entries of this sequence. We state this
conjecture: every such prime has a digit 1.

Conventions: decimal digits are `Nat.digits 10 p`; zeroless means `0 ∉ Nat.digits 10 p`; the next
prime after p is `sInf {q | p < q ∧ q.Prime}`.
-/

namespace OMA.S_oeis_a157655

/-- The next prime after p. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- p is a term of A157655. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ 0 ∉ Nat.digits 10 p ∧
    nextPrime p = p + (Nat.digits 10 p).sum + (Nat.digits 10 p).prod

theorem main : ∀ p : ℕ, IsTerm p → 1 ∈ Nat.digits 10 p := by
  sorry

end OMA.S_oeis_a157655
