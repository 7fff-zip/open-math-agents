import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# First conjecture of A308669
Source: https://oeis.org/A308669 (Petros Hadjicostas, June 2019)
Credit: @NOELOO6

The recurrence uses the two least larger numbers coprime to the running
sum. The theorem gives the stated decimal prefix and the limiting ratio.
The separate second conjecture concerns exact equalities of increments.
-/
namespace OMA.S_oeis_a308669
open Filter
open scoped Topology
noncomputable section

def next (p s : ℕ) := sInf {x : ℕ | p<x ∧ x.Coprime s}

def step (st : ℕ×ℕ) : ℕ×ℕ :=
  let x := next st.1 st.2
  let y := next x st.2
  (x+y,st.2+(x+y))

def state (seed : ℕ) : ℕ → ℕ×ℕ
  | 0 => (seed,1+seed)
  | i+1 => step (state seed i)

def term (seed n : ℕ) := if n=1 then 1 else if n=2 then seed else (state seed (n-2)).1

theorem main : ∃ c : ℝ, 1.0136719224974731811≤c ∧ c<1.0136719224974731811+1/10^19 ∧
    Tendsto (fun n : ℕ => (term 3 n:ℝ)/2^(n+1)) atTop (𝓝 c) := by
  sorry

end
end OMA.S_oeis_a308669
