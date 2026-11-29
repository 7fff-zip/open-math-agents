import Mathlib

/-! # Factor frequencies for the two-block substitution in OEIS A357448

Dekking introduced the word in 2023. Cassaigne, Espinoza, Rigo and
Stipulanti identified it as the three-uniform image of the standard
base-3/2 Thue--Morse sequence and proved the one-letter frequency theorem
and its dyadic residue-class version (arXiv:2602.21895).
-/

namespace OMA.S_oeis_a357448

/-- Dekking's fixed point starting at 0. Each input pair (x,y) produces
the output triple (x,!x,x). Bits and starting positions are zero-based. -/
def word (n : Nat) : Bool :=
  if h : n=0 then false else
    if n%3=1 then !(word (2*(n/3))) else word (2*(n/3))
termination_by n
decreasing_by all_goals omega

def occurs : List Bool → Nat → Bool
  | [],_ => true
  | c::w,i => decide (word i=c) && occurs w (i+1)

def frequency (w : List Bool) (v : ℝ) : Prop :=
  Filter.Tendsto (fun N : Nat =>
    (∑ i ∈ Finset.range N, if occurs w i then (1:ℝ) else 0)/N) Filter.atTop (nhds v)

theorem main : ∃ μ : List Bool → ℝ, (∀ w, frequency w (μ w)) ∧
    (∀ w, μ (w.map (!·))=μ w) ∧ μ [false,false]=1/10 ∧ μ [false,true]=4/10 := by
  sorry

end OMA.S_oeis_a357448
