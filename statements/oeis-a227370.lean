import Mathlib

/-! # First occurrences of run-length-coded partition weights (A227370) -/

namespace OMA.S_oeis_a227370

/-- A positive binary integer begins in 1. Each remaining symbol
records whether the next bit changes. -/
def afterBit (previous change : Bool) := if change then !previous else previous

def appendMoves (acc : Nat) (previous : Bool) : List Bool → Nat
  | [] => acc
  | x::xs => let b := afterBit previous x; appendMoves (2*acc+b.toNat) b xs

def code := appendMoves 1 true

/-- Scan from the least significant end. A longer run increments
the current part; crossing a boundary adds the current part again.
The pair stores the current part and the sum of the parts. -/
def partitionData : List Bool → Nat × Nat
  | [] => (1,1)
  | true::xs => let v := partitionData xs; (v.1,v.2+v.1)
  | false::xs => let v := partitionData xs; (v.1+1,v.2+1)

noncomputable def minimumCode (m : Nat) : Nat :=
  sInf {v | ∃ xs : List Bool, (partitionData xs).2=m ∧ code xs=v}

/-- The weight occupying position n when the minimum codes for all
partition weights are put in increasing order. The empty partition
has code zero. -/
noncomputable def firstWeight (n : Nat) : Nat :=
  sInf {m | minimumCode m=Nat.nth (fun v => v∈Set.range minimumCode) n}

/-- The even endpoint of the pair containing m is m+m%2. -/
def exchange (m : Nat) : Nat :=
  if m=0 then 0 else if (Nat.sqrt (m+m%2))%2=0 then
    if m%2=1 then m+1 else m-1
  else m

theorem main : (∀ n : Nat, firstWeight n=exchange n) ∧ Function.Involutive firstWeight ∧
    (∀ k : Nat, (Nat.sqrt (2*k))%2=0 ↔ ∃ a : Nat, 2*a^2≤k ∧ k≤2*a^2+2*a) := by
  sorry

end OMA.S_oeis_a227370
