import OMAStatements.S_mo_92083
import Mathlib

open OMA.S_mo_92083

namespace Proof_mo_92083

theorem main : ∀ n : ℕ, 0 < answer n ∧ ∀ t : ℕ,
    (∀ (α : Type) (s : Fin n → α), reorder^[t] s = s) ↔ answer n ∣ t := by
  intro n
  have iter {α : Type} (t : ℕ) (s : Fin n → α) (i : Fin n) :
      (reorder^[t] s) i = s (((indices n)^t) i) := by
    induction t generalizing i with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply',reorder,ih,pow_succ,Equiv.Perm.mul_apply]
  rw [answer,Equiv.Perm.lcm_cycleType]
  refine ⟨orderOf_pos _,?_⟩
  intro t
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    apply Equiv.ext
    intro i
    have he := congrFun (h (Fin n) id) i
    simpa only [iter,id_eq,Equiv.Perm.one_apply] using he
  · intro h α s
    funext i
    simp [iter,h]

end Proof_mo_92083

theorem OMA.solution : type_of% @OMA.S_mo_92083.main := Proof_mo_92083.main
