import Mathlib

/-!
There is no universal bound. For each prime p the operation x*y = y+1 on Z/p
is left self-distributive. In any embedding into a hull, a coordinate separating
0 and 1 must have exact period p under one unary operation on the alphabet.
Thus even allowing arbitrary operations on a smaller alphabet cannot work.

Source: https://mathoverflow.net/questions/289277
-/

namespace OMA.S_mo_289277

def LD {X : Type} (op : X → X → X) : Prop :=
  ∀ x y z, op x (op y z) = op (op x y) (op x z)

def hull {Y : Type} {n : ℕ} (t : (Fin n → Y) → Y → Y)
    (u v : Fin n → Y) : Fin n → Y := fun i => t u (v i)

theorem main : ∀ N : ℕ, ∃ (X : Type) (_ : Fintype X) (op : X → X → X), LD op ∧
    ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ N → ∀ (n : ℕ)
    (t : (Fin n → Y) → Y → Y) (e : X → Fin n → Y),
      Function.Injective e → ¬ ∀ x y, e (op x y) = hull t (e x) (e y) := by sorry

end OMA.S_mo_289277
