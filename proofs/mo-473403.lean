import OMAStatements.S_mo_473403

open OMA.S_mo_473403 Filter
open scoped Topology

private lemma sum_squares_scale (v : List ℝ) (c : ℝ) :
    ((v.map fun x => c * x).map fun x => x ^ 2).sum =
      c ^ 2 * (v.map fun x => x ^ 2).sum := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_dot_scale (v : List ℝ) (c : ℝ) :
    (v.zipWith (· * ·) (v.map fun x => c * x)).sum =
      c * (v.map fun x => x ^ 2).sum := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
    ring

private lemma step_norm (p : ℝ × List ℝ) (t : ℝ) (hp : lorentzNormSq p = 1) :
    lorentzNormSq (step t p) = 1 := by
  simp only [lorentzNormSq, step, List.map_cons, List.sum_cons, sum_squares_scale]
  calc
    _ = Real.cosh t ^ 2 * lorentzNormSq p - Real.sinh t ^ 2 := by
      unfold lorentzNormSq
      ring
    _ = 1 := by rw [hp, mul_one, Real.cosh_sq_sub_sinh_sq]

private lemma step_product (p : ℝ × List ℝ) (t : ℝ) (hp : lorentzNormSq p = 1) :
    lorentzProduct (p.1, 0 :: p.2) (step t p) = Real.cosh t := by
  simp only [lorentzProduct, step, List.zipWith_cons_cons, List.sum_cons,
    zero_mul, zero_add, sum_dot_scale]
  calc
    _ = Real.cosh t * lorentzNormSq p := by unfold lorentzNormSq; ring
    _ = _ := by rw [hp, mul_one]

private lemma walk_norm (a : ℕ → ℝ) (n : ℕ) : lorentzNormSq (walk a n) = 1 := by
  induction n with
  | zero => norm_num [walk, lorentzNormSq]
  | succ n ih => exact step_norm _ _ ih

private lemma walk_time (a : ℕ → ℝ) (n : ℕ) :
    (walk a n).1 = ∏ i ∈ Finset.range n, Real.cosh (a i) := by
  induction n with
  | zero => simp [walk]
  | succ n ih => simp [walk, step, ih, Finset.prod_range_succ, mul_comm]

private lemma rademacher_factorization (a : ℕ → ℝ) (n : ℕ) :
    rademacherMoment a n = ∏ i ∈ Finset.range n, Real.cosh (a i) := by
  unfold rademacherMoment
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => Real.exp (if b then a i else -a i))]
  have h (i : Fin n) :
      (∑ b : Bool, Real.exp (if b then a i else -a i)) = 2 * Real.cosh (a i) := by
    rw [Fintype.sum_bool]
    simp only [if_true, if_false, Bool.false_eq_true, Real.cosh_eq]
    ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => Real.cosh (a i)) n]
  field_simp

private lemma rademacher_limit (a : ℕ → ℝ) (ha : Summable (fun i => (a i) ^ 2)) :
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (rademacherMoment a) atTop (𝓝 (Real.cosh r)) := by
  let P (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, Real.cosh (a i)
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => by
    dsimp only [P]
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun i _ => (Real.cosh_pos (a i)).le) (Real.one_le_cosh _)
  have hbound : BddAbove (Set.range P) := by
    refine ⟨Real.exp ((∑' i, (a i) ^ 2) / 2), ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      P n ≤ ∏ i ∈ Finset.range n, Real.exp ((a i) ^ 2 / 2) := by
        exact Finset.prod_le_prod (fun i _ => (Real.cosh_pos (a i)).le)
          (fun i _ => Real.cosh_le_exp_half_sq _)
      _ = Real.exp ((∑ i ∈ Finset.range n, (a i) ^ 2) / 2) := by
        rw [Finset.sum_div, Real.exp_sum]
      _ ≤ _ := Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (ha.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (a i))) (by norm_num)
  have hsup : 1 ≤ ⨆ n, P n := by
    have hzero : P 0 = 1 := by simp [P]
    exact hzero ▸ le_ciSup hbound 0
  refine ⟨Real.arcosh _, Real.arcosh_nonneg hsup, ?_⟩
  rw [Real.cosh_arcosh hsup]
  have hP : rademacherMoment a = P := funext (rademacher_factorization a)
  rw [hP]
  exact tendsto_atTop_ciSup hmono hbound

theorem OMA.solution : type_of% @OMA.S_mo_473403.main := by
  intro a ha
  refine ⟨?_, rademacher_limit a ha⟩
  intro n
  have hp : 0 < (walk a n).1 := by
    rw [walk_time]
    exact Finset.prod_pos fun i _ => Real.cosh_pos _
  exact ⟨walk_norm a n, hp, step_product _ _ (walk_norm a n),
    (walk_time a n).trans (rademacher_factorization a n).symm⟩
