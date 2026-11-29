import OMAStatements.S_mo_269366
import Mathlib

/-!
Taking `b = a` gives `a = min a a ≤ a + a ≤ max a a = a`, so `a + a = a` and hence `a = 0`,
which is impossible for the constant vector `1` (this is the observation made in the comments
on the question).
-/

open OMA.S_mo_269366 in
theorem OMA.solution : type_of% @OMA.S_mo_269366.main := by
  intro k hk _ h
  let a : NZ k := ⟨fun _ => 1, fun h0 => by simpa using congrFun h0 ⟨0, hk⟩⟩
  obtain ⟨h1, h2⟩ := h a a
  rw [min_self] at h1
  rw [max_self] at h2
  have he : add a a = a := le_antisymm h2 h1
  have := congrFun (congrArg Subtype.val he) ⟨0, hk⟩
  simp [add, a] at this
