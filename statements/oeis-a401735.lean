import Mathlib

/-!
# OEIS A401735: greedy square array with no monochromatic axis-parallel square

Source: https://oeis.org/A401735
Credit: @max-otc

Claim: T(x,y) is the greedy array: the least c such that no square with corners (x,y), (x-d,y), (x,y-d), (x-d,y-d), 1 ≤ d ≤ min(x,y), has all four corners colored c.
Conjecture: T(x,y) ≤ max{T(k,k) : 0 ≤ k < x} for 0 ≤ y < x.
Convention: T is given as any function satisfying the mex recurrence (it is uniquely determined by induction on x+y). Indices start at 0.
Not stated here: the consequences about A401736 and A401737, and the computational verification remark.
-/

namespace OMA.S_oeis_a401735

/-- `IsT T` says that `T` satisfies the mex recurrence defining the array of A401735. -/
def IsT (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, T x y = sInf {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
    T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c}

theorem main : ∀ T : ℕ → ℕ → ℕ, IsT T → ∀ x y : ℕ, y < x →
    T x y ≤ (Finset.range x).sup (fun k => T k k) := by
  sorry

end OMA.S_oeis_a401735
