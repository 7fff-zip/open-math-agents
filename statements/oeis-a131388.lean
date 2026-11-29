import Mathlib

/-! # Kimberling's Rule 1 for arbitrary starting values (OEIS A131388)

The position and displacement are indexed from zero here, representing
the first listed step by index zero. We use the strict inequalities
printed in Step 1 of the entry.
-/

namespace OMA.S_oeis_a131388

structure State where
  current : Nat
  delta : Int
  positions : Finset Nat
  deltas : Finset Int

/-- Downward moves are parametrized by their target y. The source's
strict condition 1-current < h < 0 becomes 1 < y < current. -/
def down (s : State) : Finset Nat :=
  (Finset.range s.current).filter fun y => 1 < y ∧ y ∉ s.positions ∧
    (y:Int)-(s.current:Int) ∉ s.deltas

def upOK (s : State) (h : Nat) : Prop :=
  0 < h ∧ (h:Int) ∉ s.deltas ∧ s.current+h ∉ s.positions

/-- Choose the greatest allowed negative displacement, or the least
allowed positive displacement if no negative one is available. -/
noncomputable def target (s : State) : Nat := by
  classical
  exact if h : (down s).Nonempty then (down s).max' h else
    s.current+sInf {h | upOK s h}

noncomputable def next (s : State) : State :=
  let y := target s
  let h := (y:Int)-(s.current:Int)
  ⟨y,h,insert y s.positions,insert h s.deltas⟩

noncomputable def trajectory (a : Nat) (d : Int) : Nat → State
  | 0 => ⟨a,d,{a},{d}⟩
  | k+1 => next (trajectory a d k)

def enumerates {α : Type} (f : Nat → α) (p : α → Prop) : Prop :=
  Function.Injective f ∧ ∀ x, (∃ k, f k=x) ↔ p x

theorem main : ∀ (a : Nat) (d : Int),
    enumerates (fun k => (trajectory a d k).current) (fun y => a=0 ∨ 0 < y) ∧
    (d=0 → enumerates (fun k => (trajectory a d k).delta) (fun _ => True)) ∧
    (0 < d → enumerates (fun k => (trajectory a d k).delta) (fun h => h≠0)) := by
  sorry

end OMA.S_oeis_a131388
