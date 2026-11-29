import OMAStatements.S_mo_403462

open OMA.S_mo_403462

open Matrix
open scoped MatrixOrder

private def liftable {d : ℕ} (p : M d × V d) : Prop :=
  ∃ B : Matrix (Option (Fin d)) (Option (Fin d)) ℝ,
    B.PosSemidef ∧ (∀ i j, B (some i) (some j) = p.1 i j) ∧
      (∀ i, B (some i) none = p.2 i)

private theorem lift_of_mem {d : ℕ} {p : M d × V d} (hp : p ∈ hull d) : liftable p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨h,rfl⟩ := hp
    let u : Option (Fin d) → ℝ := Option.elim' 1 h
    exact ⟨vecMulVec u u, by simpa using posSemidef_vecMulVec_self_star u,
      fun _ _ => rfl, fun i => by simp [u, vecMulVec, generator]⟩
  | zero => exact ⟨0, .zero, fun _ _ => rfl, fun _ => rfl⟩
  | add p q _ _ hp hq =>
    obtain ⟨B,hB,h₁,h₂⟩ := hp
    obtain ⟨C,hC,h₃,h₄⟩ := hq
    exact ⟨B+C,hB.add hC,fun i j => congrArg₂ (·+·) (h₁ i j) (h₃ i j),
      fun i => congrArg₂ (·+·) (h₂ i) (h₄ i)⟩
  | smul a p _ hp =>
    obtain ⟨B,hB,h₁,h₂⟩ := hp
    exact ⟨(a:ℝ) • B,hB.smul a.2,fun i j => congrArg ((a:ℝ) * ·) (h₁ i j),
      fun i => congrArg ((a:ℝ) * ·) (h₂ i)⟩

private theorem column_mem {d : ℕ} (h : V d) (a : ℝ) :
    (vecMulVec h h, a • h) ∈ hull d := by
  have gen (v : V d) : generator v ∈ hull d := PointedCone.subset_hull ⟨_, rfl⟩
  by_cases ha : a = 0
  · subst a
    have H := (hull d).smul_mem (by norm_num : (0 : ℝ) ≤ 1/2)
      ((hull d).add_mem (gen h) (gen (-h)))
    convert H using 1
    apply Prod.ext
    · ext i j
      change h i * h j = (1/2 : ℝ) * (h i * h j + -h i * -h j)
      ring
    · funext i
      change 0 * h i = (1/2 : ℝ) * (h i + -h i)
      ring
  · have H := (hull d).smul_mem (sq_nonneg a)
        (gen (fun i => h i / a))
    convert H using 1
    apply Prod.ext
    · ext i j
      change h i * h j = a^2 * ((h i / a) * (h j / a))
      field_simp
    · funext i
      change a * h i = a^2 * (h i / a)
      field_simp

private theorem gram {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℝ}
    (hB : B.PosSemidef) : ∃ C : Matrix I I ℝ, ∀ i j, B i j = ∑ k, C k i * C k j := by
  let C := CFC.sqrt B
  have hC : Cᴴ = C := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have heq : Cᴴ * C = B := by rw [hC, ← sq]; exact CFC.sq_sqrt B hB.nonneg
  exact ⟨C, fun i j => by simpa only [mul_apply, conjTranspose_apply, star_trivial] using congrFun (congrFun heq.symm i) j⟩

theorem OMA.solution : type_of% @OMA.S_mo_403462.main := by
  classical
  intro d A v
  constructor
  · refine ⟨lift_of_mem, ?_⟩
    rintro ⟨B,hB,hA,hv⟩
    obtain ⟨C,hC⟩ := gram hB
    let t (k : Option (Fin d)) : M d × V d :=
      (vecMulVec (fun i => C k (some i)) (fun i => C k (some i)),
        C k none • (fun i => C k (some i)))
    have ht : ∑ k, t k ∈ hull d := (hull d).sum_mem (fun k _ => column_mem _ _)
    have eqn : (∑ k, t k) = (A,v) := by
      apply Prod.ext
      · ext i j
        simpa [t, Prod.fst_sum, Matrix.sum_apply, vecMulVec] using (hC (some i) (some j)).symm.trans (hA i j)
      · funext i
        simpa [t, Prod.snd_sum, Finset.sum_apply, mul_comm] using (hC (some i) none).symm.trans (hv i)
    rwa [eqn] at ht
  · constructor
    · intro H
      obtain ⟨B,hB,hA,hv⟩ := lift_of_mem H
      obtain ⟨C,hC⟩ := gram hB
      funext i
      have hz : ∑ k, C k (some i) * C k (some i) = 0 := (hC _ _).symm.trans (hA i i)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (C k (some i)))).mp hz
      change ∀ j, B (some j) none = v j at hv
      change v i = 0
      rw [← hv, hC]
      exact Finset.sum_eq_zero (fun k hk => by
        have hh := hall k hk
        have hc : C k (some i) = 0 := by nlinarith
        simp [hc])
    · rintro rfl
      exact (hull d).zero_mem
