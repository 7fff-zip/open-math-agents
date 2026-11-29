import OMAStatements.S_mo_352752

open Metric

private lemma halfBall_counterexample (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (M : Submodule ℝ X) :
    (fun g : StrongDual ℝ (X ⧸ M) => g.comp M.mkQL) '' {g | ‖g‖ ≤ 1} ≠
      closedBall (0 : StrongDual ℝ X) (1 / 2) := by
  intro h
  have hM : M = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    by_contra! hx'
    have hx0 : x ≠ 0 := fun hz => hx' (by simp [hz])
    obtain ⟨f, hfn, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
    let f' : StrongDual ℝ X := (1 / 2 : ℝ) • f
    have hf' : f' ∈ closedBall (0 : StrongDual ℝ X) (1 / 2) := by
      simp [f', norm_smul, hfn]
    rw [← h] at hf'
    obtain ⟨g, -, hg⟩ := hf'
    have hzero : M.mkQL x = 0 := by
      change (Submodule.Quotient.mk x : X ⧸ M) = 0
      exact (Submodule.Quotient.mk_eq_zero M).2 hx
    have hvalue := congrArg (fun k : StrongDual ℝ X => k x) hg
    change g (M.mkQL x) = (1 / 2 : ℝ) * f x at hvalue
    rw [hzero, map_zero, hfx] at hvalue
    exact hx0 (norm_eq_zero.mp ((mul_eq_zero.mp hvalue.symm).resolve_left (by norm_num)))
  subst M
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let M : Submodule ℝ X := ⊥
  obtain ⟨f, hfn, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  let fbar : StrongDual ℝ (X ⧸ M) := M.liftQL f bot_le
  have hlift (y : X) : fbar (M.mkQL y) = f y := by
    simp [fbar, Submodule.liftQL_apply]
  have hbar : ‖fbar‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨y, hy, hyn⟩ := Submodule.Quotient.norm_mk_lt z hε
    have hy' : M.mkQL y = z := by
      exact hy
    calc
      ‖fbar z‖ = ‖f y‖ := by rw [← hy', hlift]
      _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
      _ ≤ ‖z‖ + ε := by simpa [hfn] using hyn.le
  have himg : f ∈ (fun g : StrongDual ℝ (X ⧸ M) => g.comp M.mkQL) '' {g | ‖g‖ ≤ 1} :=
    ⟨fbar, hbar, ContinuousLinearMap.ext hlift⟩
  change (fun g : StrongDual ℝ (X ⧸ M) => g.comp M.mkQL) '' {g | ‖g‖ ≤ 1} =
    closedBall (0 : StrongDual ℝ X) (1 / 2) at h
  rw [h, mem_closedBall_zero_iff, hfn] at himg
  norm_num at himg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352752.main) := by
  intro h
  let A : Set (StrongDual ℝ ℝ) := closedBall 0 (1 / 2)
  have hA : A ⊆ closedBall 0 1 := by
    exact closedBall_subset_closedBall (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hb : Balanced ℝ A := balanced_closedBall_zero
  obtain ⟨M, -, hM⟩ :=
    h ℝ A isClosed_closedBall (convex_closedBall _ _) hb hA
  exact halfBall_counterexample ℝ M hM
