import OMAStatements.S_mo_289277
import Mathlib

namespace OMA.P289277

open OMA.S_mo_289277

theorem main : ∀ N : ℕ, ∃ (X : Type) (_ : Fintype X) (op : X → X → X), LD op ∧
    ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ N → ∀ (n : ℕ)
    (t : (Fin n → Y) → Y → Y) (e : X → Fin n → Y),
      Function.Injective e → ¬ ∀ x y, e (op x y) = hull t (e x) (e y) := by
  intro N
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes (N+1)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨ZMod p, inferInstance, fun _ y => y+1, fun _ _ _ => rfl, ?_⟩
  intro Y _ hY n t e inj law
  have sep : e 0 ≠ e 1 := fun h => zero_ne_one (inj h)
  obtain ⟨i,hi⟩ : ∃ i, e 0 i ≠ e 1 i := by
    by_contra! h
    exact sep (funext h)
  let F : Y → Y := t (e 0)
  have next (y : ZMod p) : e (y+1) i = F (e y i) := congrFun (law 0 y) i
  have orbit (k : ℕ) : F^[k] (e 0 i) = e (k : ZMod p) i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, next]
  have per : Function.IsPeriodicPt F p (e 0 i) := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt] using orbit p
  have notfix : ¬ Function.IsFixedPt F (e 0 i) := by
    intro hf
    apply hi
    simpa [Function.IsFixedPt] using ((next 0).trans hf).symm
  rcases (Nat.dvd_prime hp).mp per.minimalPeriod_dvd with h | h
  · exact notfix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  · have bound := Function.minimalPeriod_le_card (f := F) (x := e 0 i)
    omega

end OMA.P289277

theorem OMA.solution : type_of% @OMA.S_mo_289277.main := OMA.P289277.main
