import Mathlib

/-!
# A question concerning the isomorphic type of continuous functions

Source: https://mathoverflow.net/questions/143033
Credit: @Aryan-Poonacha

-/

namespace OMA.S_mo_143033

/-- Continuity outside some bounded open interval containing zero is equivalent
to continuity at all points of sufficiently large absolute value (enlarge
the interval to put its endpoints in the region of continuity). -/
def S : Subring (ℝ → ℝ) where
  carrier := {f | ∃ r : ℝ, ∀ x : ℝ, r < |x| → ContinuousAt f x}
  one_mem' := ⟨0, fun _ _ => continuousAt_const⟩
  zero_mem' := ⟨0, fun _ _ => continuousAt_const⟩
  add_mem' := by
    rintro f g ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨max r s, fun x hx => (hr x ((le_max_left ..).trans_lt hx)).add
      (hs x ((le_max_right ..).trans_lt hx))⟩
  mul_mem' := by
    rintro f g ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨max r s, fun x hx => (hr x ((le_max_left ..).trans_lt hx)).mul
      (hs x ((le_max_right ..).trans_lt hx))⟩
  neg_mem' := by
    rintro f ⟨r, hr⟩
    exact ⟨r, fun x hx => (hr x hx).neg⟩

theorem main : ∃ (X : Type*) (_ : TopologicalSpace X),
    T35Space X ∧ Nonempty (S ≃+* C(X, ℝ)) := by
  sorry

end OMA.S_mo_143033
