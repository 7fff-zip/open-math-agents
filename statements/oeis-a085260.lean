import Mathlib

/-! # Ratio-determined insertion and OEIS A085260

John W. Layman defined the simultaneous insertion process in 2003.
The OEIS record conjectures a linear recurrence at ratio 0.0833344.
-/

namespace OMA.S_oeis_a085260

/-- For the ratio A/B, insert x+y between adjacent x,y exactly when
A*y ≤ B*x. Every neighboring pair is examined in the original row. -/
def insertRow (A B : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x::y::w => if A*y ≤ B*x then x::(x+y)::insertRow A B (y::w)
                else x::insertRow A B (y::w)

def row (A B : Nat) : Nat → List Nat
  | 0 => [1,1]
  | t+1 => insertRow A B (row A B t)

def stabilizes (A B : Nat) (v : Nat → Nat) : Prop :=
  ∀ i, ∃ s, ∀ t ≥ s, (row A B t)[i]?=some (v i)

/-- Consecutive pairs, indexed from the initial pair (1,y). -/
def pairs (d y : Nat) : Nat → Nat × Nat
  | 0 => (1,y)
  | n+1 => let q := pairs d y n
           (q.2,(q.2-q.1)+(d+1)*q.2)

def term (d y : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (pairs d y n).2

theorem main : ∃ v : Nat → Nat, stabilizes 13021 156250 v ∧ v 0=1 ∧ v 1=12 ∧
    ∀ n, v (n+2)+v n=13*v (n+1) := by
  sorry

end OMA.S_oeis_a085260
