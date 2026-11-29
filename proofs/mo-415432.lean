import OMAStatements.S_mo_415432
import Mathlib

open OMA.S_mo_415432

private theorem maskMoment (m : ℕ) (c : Fin m → ℝ) (s : ℝ) :
    4 * (∑ b : Fin m → Bool, (s + ∑ j, if b j then c j else 0)^2) =
      (2:ℝ)^m * ((2*s + ∑ j, c j)^2 + ∑ j, (c j)^2) := by
  induction m generalizing s with
  | zero => simp; ring
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, e,
               Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
               if_false, if_true, zero_add]
    have h0 := ih (fun j => c j.succ) s
    have h1 := ih (fun j => c j.succ) (s + c 0)
    simp_rw [← add_assoc]
    rw [pow_succ]
    linear_combination h0 + h1

theorem OMA.solution : type_of% @OMA.S_mo_415432.main := by
  classical
  constructor
  · intro m d N W u v b hN
    dsimp only
    generalize hc : (fun j => ∑ i, v i * W i j * u j) = c
    constructor
    · have hs (mask : Fin m → Bool) : score W u v mask = ∑ j, if mask j then c j else 0 := by
        subst c
        unfold score
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        cases mask j <;> simp
      simp_rw [hs]
      have hb := maskMoment m c 0
      simp only [zero_add, mul_zero] at hb
      apply (div_eq_div_iff (by positivity) (by norm_num)).2
      subst c
      simpa only [mul_comm] using hb
    · let y := fun k => score W u v (b k)
      let a := (∑ k, y k) / N
      have hn : (N : ℝ) ≠ 0 := by positivity
      have ha : a * N = ∑ k, y k := div_mul_cancel₀ _ hn
      change (∑ k, y k ^ 2) / N = a^2 + (∑ k, (y k-a)^2) / N
      have hsum : (∑ k, (y k-a)^2) = (∑ k, y k^2) - 2 * (∑ k, y k) * a + N*a^2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                 ← Finset.mul_sum]
        simp
      rw [hsum, ← ha]
      field_simp
      ring
  · intro m d
    refine ⟨fun _ j => if j = 0 then 1 else 0, fun j => if j = 1 then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      simp
    · simp
    · intro v mask
      unfold score
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases h : j = 0
      · subst j
        have hn : (0 : Fin (m+2)) ≠ 1 := by exact Fin.zero_ne_one
        simp [hn]
      · simp [h]
