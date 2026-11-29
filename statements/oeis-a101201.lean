import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The limiting density of four-dependent sets on square toroidal kings graphs

Source: https://oeis.org/A101201
Credit: @k-irona

Ionascu, Pritikin and Wright, American Mathematical Monthly 115 (2008),
820–836, doi:10.1080/00029890.2008.11920596.
The parameter n below gives side n+1 so only positive board sizes are used.
Directions are counted with multiplicity, as in the source for small tori.
-/

namespace OMA.S_oeis_a101201

abbrev Point (n : ℕ) := ZMod (n+1) × ZMod (n+1)

def shift {n : ℕ} (v : Point n) (a b : ℤ) : Point n :=
  (v.1 + a, v.2 + b)

def directions : List (ℤ × ℤ) :=
  [(-1,-1), (0,-1), (1,-1), (-1,0), (1,0), (-1,1), (0,1), (1,1)]

def Legal {n : ℕ} (board : Point n → Bool) : Prop :=
  ∀ v, board v = true →
    (directions.map (fun d => (board (shift v d.1 d.2)).toNat)).sum ≤ 4

/-- Maximum number of kings on a board of side n+1. -/
noncomputable def kings (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset (Point n → Bool)).sup fun board =>
    if Legal board then ∑ v, (board v).toNat else 0

open Filter Topology

theorem main : Tendsto (fun n : ℕ => (kings n : ℝ) / ((n : ℝ)+1)^2)
    atTop (𝓝 (3/5 : ℝ)) := by
  sorry

end OMA.S_oeis_a101201
