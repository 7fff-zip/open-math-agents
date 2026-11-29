import Mathlib

/-!
# A215056: a(n) = smallest k such that k is both a sum of n nonzero squares and 50-n nonzero squares.

Source: https://oeis.org/A215056
Credit: @JeremyDevs

Formalizes the conjecture recorded in the COMMENTS of OEIS A215056 (Jon Perry, Aug 01 2012):
Conjecture: If a vector (x1,...,x50) is a zero to a signature S, then it is only also a zero for
S' and no other signature T. {S' is the complement signature of S - all the signs are reversed,
so if S=(+,-,-,+,-) then S' is (-,+,+,-,+)}.

Note: the entry itself records right after the conjecture that it is (trivially) false, and then
states a modified conjecture. This file formalizes the conjecture as first printed, so the
expected resolution is a disproof.

Conventions:
* The comments of the entry consider equations Sum_{i=1..50} s_i (x_i)^2 = 0, with each sign
  s_i in {1, -1}, over 50 variables (the Minkowski signature over 50 variables). A signature
  is a choice of sign for each of the 50 coordinates; it is rendered as `S : Fin 50 → Bool`,
  where `true` stands for `+` and `false` for `-`. The complement signature S' is
  `fun i => !S i`.
* A vector `x : Fin 50 → ℤ` is a zero to the signature `S` when
  `∑ i, (if S i then 1 else -1) * x i ^ 2 = 0`.
* The entry speaks of integer zeros built from nonzero squares, so the theorem quantifies over
  integer vectors with all coordinates nonzero. This hypothesis only weakens the statement.
* The conjecture is read as: for every such vector `x` and all signatures `S` and `T`, if `x` is
  a zero to both `S` and `T`, then `T = S` or `T` is the complement of `S`.
-/

namespace OMA.S_oeis_a215056

/-- The quadratic form of signature `S` over 50 integer variables, evaluated at `x`. -/
def form (S : Fin 50 → Bool) (x : Fin 50 → ℤ) : ℤ :=
  ∑ i, (if S i then (1 : ℤ) else -1) * x i ^ 2

/-- `x` is a zero to the signature `S`. -/
def IsZeroOf (S : Fin 50 → Bool) (x : Fin 50 → ℤ) : Prop :=
  form S x = 0

/-- The complement signature `S'`: all the signs reversed. -/
def compl (S : Fin 50 → Bool) : Fin 50 → Bool :=
  fun i => !S i

/-- The conjecture: a vector that is a zero to `S` is a zero to no signature other than `S` and
its complement `S'`. -/
theorem main : ∀ x : Fin 50 → ℤ, (∀ i, x i ≠ 0) → ∀ S T : Fin 50 → Bool,
    IsZeroOf S x → IsZeroOf T x → T = S ∨ T = compl S := by
  sorry

end OMA.S_oeis_a215056
