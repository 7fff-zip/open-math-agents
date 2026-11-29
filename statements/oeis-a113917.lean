import Mathlib

/-!
# Finiteness of iterated zero-split squaring

Source: https://oeis.org/A113917. Split the base-`b` expansion of a
square into nonempty maximal blocks of nonzero digits. `Nat.digits`
and `Nat.ofDigits` both use the least significant digit first.
-/

namespace OMA.S_oeis_a113917

def ZeroSplit (b x y : ℕ) : Prop :=
  ∃ left block right : List ℕ,
    Nat.digits b (x ^ 2) = left ++ block ++ right ∧ block ≠ [] ∧
    (∀ d ∈ block, d ≠ 0) ∧ (left = [] ∨ left.getLast? = some 0) ∧
    (right = [] ∨ right.head? = some 0) ∧ y = Nat.ofDigits b block

theorem main :
    ∀ b : ℕ, 2 ≤ b → ∃ m : ℕ,
      IsGreatest {y | Relation.ReflTransGen (ZeroSplit b) 2 y} m := by
  sorry

end OMA.S_oeis_a113917
