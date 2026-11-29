import Mathlib

/-!
# MathOverflow 415671: coprime matching of the divisors of n with 1..d(n)

Source: https://mathoverflow.net/questions/415671
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A positive integer n is called matchable if there is a coprime matching of its d(n) divisors with
the set of the first d(n) positive integers, i.e. a bijection from one set to the other in which
corresponding numbers are coprime. The question states that 36 is not matchable while 54 is, and
then asks whether matchable integers are more numerous than non-matchable ones.

Formalization notes:
* The density question is not formalized. We formalize the two explicit facts stated in the
  question: 36 is not matchable and 54 is matchable.
* Matchable n: there is a map f on the naturals that is a bijection from the divisors of n onto
  {1, ..., d(n)} (`Set.BijOn`) with `Nat.Coprime d (f d)` for every divisor d of n.
-/

namespace OMA.S_mo_415671

/-- `n` is matchable: its divisors can be bijectively and coprimely matched with `1..d(n)`. -/
def Matchable (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.BijOn f (n.divisors : Set ℕ) (Finset.Icc 1 n.divisors.card : Set ℕ) ∧
    ∀ d ∈ n.divisors, Nat.Coprime d (f d)

theorem main : ¬ Matchable 36 ∧ Matchable 54 := by sorry

end OMA.S_mo_415671
