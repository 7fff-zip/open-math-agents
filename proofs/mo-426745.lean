import OMAStatements.S_mo_426745
import Mathlib

open OMA.S_mo_426745

theorem OMA.solution : type_of% @OMA.S_mo_426745.main := by
  classical
  intro n m hn
  constructor
  · rintro ⟨code,h⟩
    have privateBit (i : Fin n) : ∃ (k : Fin m) (b : Bool),
        code i k ≠ b ∧ ∀ j, j ≠ i → code j k = b := by
      obtain ⟨J,v,hv⟩ := h {j | j ≠ i}
      have fail : ¬ ∀ k ∈ J, code i k = v k := fun hall => (hv i).mpr hall rfl
      push Not at fail
      obtain ⟨k,hk,hi⟩ := fail
      exact ⟨k,v k,hi,fun j hj => (hv j).mp hj k hk⟩
    choose k b hne hrest using privateBit
    have inj : Function.Injective k := by
      intro i j he
      by_contra hij
      obtain ⟨z,hzi,hzj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
      have hb : b i = b j := by rw [← hrest i z hzi, ← hrest j z hzj, he]
      apply hne i
      rw [he,hb]
      exact hrest j i hij
    simpa using Fintype.card_le_of_injective k inj
  · intro hnm
    let e : Fin n → Fin m := Fin.castLE hnm
    have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun j : Fin m => j.val) h)
    refine ⟨fun i k => decide (e i = k), ?_⟩
    intro S
    refine ⟨e '' Sᶜ, fun _ => false, ?_⟩
    intro i
    constructor
    · rintro hi k ⟨j,hj,rfl⟩
      have ne : e i ≠ e j := fun eq => hj (he eq ▸ hi)
      simp [ne]
    · intro h
      by_contra hi
      have hh := h (e i) ⟨i,hi,rfl⟩
      simp at hh
