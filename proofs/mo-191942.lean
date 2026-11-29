import OMAStatements.S_mo_191942
import Mathlib

private noncomputable def A (t : ℝ) : ℝ := 1/4 + t^4
private noncomputable def Q (t : ℝ) : ℝ := 1/2 + 19/16*t^2 + 9/16*t^4

private theorem hA (t : ℝ) : A t ≠ 0 := by unfold A; positivity
private theorem hQ (t : ℝ) : 0 < Q t := by unfold Q; positivity

private noncomputable def H : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.2, p.2 + Q p.2 + A p.2 * (p.1 - p.2))
  invFun p := (p.1 + (p.2 - p.1 - Q p.1) / A p.1, p.1)
  left_inv p := by
    ext <;> simp only <;> field_simp [hA] <;> ring
  right_inv p := by
    ext <;> simp only <;> field_simp [hA] <;> ring
  continuous_toFun := by unfold A Q; fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (continuous_fst.add (Continuous.div ?_ ?_ fun p => hA _)) continuous_fst
    · unfold Q; fun_prop
    · unfold A; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_191942.main := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  have hn : ∀ x, H x ≠ x := fun x h => by
    have h1 : x.2 = x.1 := congrArg Prod.fst h
    have : x.2 + Q x.2 + A x.2 * (x.1 - x.2) = x.2 := congrArg Prod.snd h
    simp [h1] at this
    linarith [hQ x.1]
  have s : ∀ x, ((e.trans H).trans e.symm) x = e.symm (H (e x)) := fun x => rfl
  have s1 : H (0, 1) = (1, 2) := by ext <;> simp [H, A, Q] <;> norm_num
  have s2 : H (1, 2) = (2, 0) := by ext <;> simp [H, A, Q] <;> norm_num
  have s3 : H (2, 0) = (0, 1) := by ext <;> simp [H, A, Q] <;> norm_num
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨(e.trans H).trans e.symm, ⟨e.symm (0, 1), Function.minimalPeriod_eq_prime ?_ ?_⟩, fun x h => hn (e x) ?_⟩
  · simp [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ, s, s1, s2, s3]
  · simp [Function.IsFixedPt, s, s1]
  · simpa [s] using congrArg e h
