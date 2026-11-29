import OMAStatements.S_mo_481863

namespace OMA.S_mo_481863.Proof

open scoped BigOperators
open Polynomial

private lemma exists_root_of_odd_natDegree (f : Polynomial ℝ) (hf : Odd f.natDegree) :
    ∃ x : ℝ, f.eval x = 0 := by
  have hdeg_pos : 0 < f.natDegree := by
    rcases hf with ⟨k, hk⟩
    omega
  have hne : f ≠ 0 := by
    intro h0; simp [h0] at hdeg_pos
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hpos : ∀ p : Polynomial ℝ, Odd p.natDegree → 0 < p.leadingCoeff → ∃ x : ℝ, p.eval x = 0 by
    rcases lt_or_gt_of_ne hlc_ne with hlt | hgt
    · obtain ⟨x, hx⟩ := hpos (-f) (by simpa using hf) (by simp [hlt])
      exact ⟨x, by simpa using hx⟩
    · exact hpos f hf hgt
  intro p hp hlc
  have hp_pos : 0 < p.natDegree := by
    rcases hp with ⟨k, hk⟩; omega
  have hp_deg : (0 : WithBot ℕ) < p.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hlc))]
    exact_mod_cast hp_pos
  have ht1 : Filter.Tendsto (fun x : ℝ => p.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hp_deg (le_of_lt hlc)
  let q : Polynomial ℝ := -(p.comp (-Polynomial.X))
  have hq_natDeg : q.natDegree = p.natDegree := by
    simp [q, Polynomial.natDegree_comp]
  have hq_lc : q.leadingCoeff = p.leadingCoeff := by
    have hneg1 : ((-1 : ℝ)) ^ p.natDegree = -1 := hp.neg_one_pow
    simp [q, Polynomial.leadingCoeff_comp, hneg1]
  have hq_deg : (0 : WithBot ℕ) < q.degree := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have : q.leadingCoeff = 0 := by simp [h0]
      linarith)]
    rw [hq_natDeg]
    exact_mod_cast hp_pos
  have ht2 : Filter.Tendsto (fun x : ℝ => q.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q hq_deg (by linarith)
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, 0 < p.eval x :=
    ht1.eventually (Filter.eventually_gt_atTop 0)
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, 0 < q.eval x :=
    ht2.eventually (Filter.eventually_gt_atTop 0)
  have hev3 : ∀ᶠ x : ℝ in Filter.atTop, (0 : ℝ) < x := Filter.eventually_gt_atTop 0
  obtain ⟨R, hR1, hR2, hR3⟩ := (hev1.and (hev2.and hev3)).exists
  have hneg : p.eval (-R) < 0 := by
    have : q.eval R = -p.eval (-R) := by simp [q, Polynomial.eval_comp]
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (p.eval (-R)) (p.eval R) := ⟨le_of_lt hneg, le_of_lt hR1⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) p.continuous.continuousOn h0mem
  exact ⟨x, hx⟩

private lemma even_natDegree_of_eval_ne_zero (f : Polynomial ℝ) (hf : ∀ x : ℝ, f.eval x ≠ 0) :
    Even f.natDegree := by
  by_contra h
  rw [Nat.not_even_iff_odd] at h
  obtain ⟨x, hx⟩ := exists_root_of_odd_natDegree f h
  exact hf x hx

private noncomputable def H (N : ℕ) (f : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ α ∈ f.support,
    Polynomial.C (f.coeff α) * (Polynomial.C 2 * Polynomial.X) ^ (α 0) *
      (1 - Polynomial.X ^ 2) ^ (α 1) * (1 + Polynomial.X ^ 2) ^ (N - α 0 - α 1)

private lemma support_sum_le_totalDegree {f : MvPolynomial (Fin 2) ℝ} {α : Fin 2 →₀ ℕ}
    (hα : α ∈ f.support) : α 0 + α 1 ≤ f.totalDegree := by
  have h1 : α.sum (fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hα
  have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

private lemma H_eval (N : ℕ) (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ N) (t : ℝ) :
    (H N f).eval t =
      (1 + t ^ 2) ^ N *
        MvPolynomial.eval ![2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)] f := by
  have hq : 1 + t ^ 2 ≠ 0 := by positivity
  rw [H, Polynomial.eval_finsetSum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α hα => ?_)
  have hle : α 0 + α 1 ≤ N := le_trans (support_sum_le_totalDegree hα) hf
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_one]
  have hpow : (1 + t ^ 2) ^ N =
      (1 + t ^ 2) ^ (N - α 0 - α 1) * (1 + t ^ 2) ^ (α 0) * (1 + t ^ 2) ^ (α 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow, div_pow, div_pow]
  field_simp [hq]

private lemma H_natDegree_le (N : ℕ) (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree ≤ N) :
    (H N f).natDegree ≤ 2 * N := by
  unfold H
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun α hα => ?_)
  have hle : α 0 + α 1 ≤ N := le_trans (support_sum_le_totalDegree hα) hf
  have hd1 : (Polynomial.C (f.coeff α)).natDegree ≤ 0 := by simp
  have hd2 : ((Polynomial.C 2 * Polynomial.X : Polynomial ℝ) ^ (α 0)).natDegree ≤ α 0 := by
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have : (Polynomial.C 2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp
    nlinarith
  have hd3 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (α 1)).natDegree ≤ 2 * α 1 := by
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    nlinarith
  have hd4 : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (N - α 0 - α 1)).natDegree ≤
      2 * (N - α 0 - α 1) := by
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    nlinarith
  have htot := le_trans (Polynomial.natDegree_mul_le)
    (add_le_add (le_trans (Polynomial.natDegree_mul_le)
      (add_le_add (le_trans (Polynomial.natDegree_mul_le) (add_le_add hd1 hd2)) hd3)) hd4)
  omega

private lemma disproof_main : ¬ type_of% @OMA.S_mo_481863.main := by
  intro hall
  let X : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
    ![![Y + 1, -X], ![X, Y - 1]]
  have hspan : Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => M p.1 p.2)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h00 : Y + 1 ∈ Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => M p.1 p.2)) :=
      Ideal.subset_span ⟨(0, 0), rfl⟩
    have h11 : Y - 1 ∈ Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => M p.1 p.2)) :=
      Ideal.subset_span ⟨(1, 1), rfl⟩
    have hcomb : MvPolynomial.C (1 / 2 : ℝ) * (Y + 1) + MvPolynomial.C (-1 / 2 : ℝ) * (Y - 1) ∈
        Ideal.span (Set.range (fun p : Fin 2 × Fin 2 => M p.1 p.2)) :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ h00) (Ideal.mul_mem_left _ _ h11)
    have hone : MvPolynomial.C (1 / 2 : ℝ) * (Y + 1) + MvPolynomial.C (-1 / 2 : ℝ) * (Y - 1) = 1 := by
      rw [mul_add, mul_sub, mul_one, mul_one]
      have h1 : MvPolynomial.C (σ := Fin 2) (1 / 2 : ℝ) + MvPolynomial.C (-1 / 2 : ℝ) = 0 := by
        rw [← map_add]; norm_num
      have h2 : MvPolynomial.C (σ := Fin 2) (1 / 2 : ℝ) - MvPolynomial.C (-1 / 2 : ℝ) = 1 := by
        rw [← map_sub]; norm_num
      linear_combination Y * h1 + h2
    rwa [hone] at hcomb
  obtain ⟨a, b, hab⟩ := hall ℝ 2 2 2 M hspan
  let N : ℕ := max (max (a 0).totalDegree (a 1).totalDegree)
    (max (b 0).totalDegree (b 1).totalDegree)
  have ha0 : (a 0).totalDegree ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha1 : (a 1).totalDegree ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb0 : (b 0).totalDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb1 : (b 1).totalDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  let P : Polynomial ℝ := H N (a 0) + Polynomial.X * H N (a 1)
  let Q : Polynomial ℝ := H N (b 0) - Polynomial.X * H N (b 1)
  have heval_eq : ∀ t : ℝ,
      (Polynomial.C 2 * P * Q).eval t = ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * N + 1)).eval t := by
    intro t
    have hq : 1 + t ^ 2 ≠ 0 := by positivity
    let v : Fin 2 → ℝ := ![2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)]
    have hev := congr_arg (MvPolynomial.eval v) hab
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, X, Y, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, map_sub, map_neg, map_one, MvPolynomial.eval_X,
      v] at hev
    have hA0 := H_eval N (a 0) ha0 t
    have hA1 := H_eval N (a 1) ha1 t
    have hB0 := H_eval N (b 0) hb0 t
    have hB1 := H_eval N (b 1) hb1 t
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    rw [hA0, hA1, hB0, hB1]
    have hpow : (1 + t ^ 2) ^ (2 * N + 1) = (1 + t ^ 2) ^ N * (1 + t ^ 2) ^ N * (1 + t ^ 2) := by
      rw [← pow_add, ← pow_succ]; ring_nf
    rw [hpow]
    have hfactor :
        2 * ((1 + t ^ 2) ^ N * MvPolynomial.eval v (a 0) +
              t * ((1 + t ^ 2) ^ N * MvPolynomial.eval v (a 1))) *
            ((1 + t ^ 2) ^ N * MvPolynomial.eval v (b 0) -
              t * ((1 + t ^ 2) ^ N * MvPolynomial.eval v (b 1))) =
        (1 + t ^ 2) ^ N * (1 + t ^ 2) ^ N * (1 + t ^ 2) *
          (MvPolynomial.eval v (a 0) *
              (((1 - t ^ 2) / (1 + t ^ 2) + 1) * MvPolynomial.eval v (b 0) +
                -(2 * t / (1 + t ^ 2)) * MvPolynomial.eval v (b 1)) +
            MvPolynomial.eval v (a 1) *
              (2 * t / (1 + t ^ 2) * MvPolynomial.eval v (b 0) +
                ((1 - t ^ 2) / (1 + t ^ 2) - 1) * MvPolynomial.eval v (b 1))) := by
      field_simp [hq]
      ring
    change 2 * ((1 + t ^ 2) ^ N * MvPolynomial.eval v (a 0) +
              t * ((1 + t ^ 2) ^ N * MvPolynomial.eval v (a 1))) *
            ((1 + t ^ 2) ^ N * MvPolynomial.eval v (b 0) -
              t * ((1 + t ^ 2) ^ N * MvPolynomial.eval v (b 1))) =
        (1 + t ^ 2) ^ N * (1 + t ^ 2) ^ N * (1 + t ^ 2)
    rw [hfactor]
    have hev' :
        MvPolynomial.eval v (a 0) *
            (((1 - t ^ 2) / (1 + t ^ 2) + 1) * MvPolynomial.eval v (b 0) +
              -(2 * t / (1 + t ^ 2)) * MvPolynomial.eval v (b 1)) +
          MvPolynomial.eval v (a 1) *
            (2 * t / (1 + t ^ 2) * MvPolynomial.eval v (b 0) +
              ((1 - t ^ 2) / (1 + t ^ 2) - 1) * MvPolynomial.eval v (b 1)) = 1 := by
      simpa [v] using hev
    rw [hev', mul_one]
  have hpoly_eq : Polynomial.C 2 * P * Q = (1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * N + 1) :=
    Polynomial.funext heval_eq
  have hP_ne_eval : ∀ t : ℝ, P.eval t ≠ 0 := by
    intro t h0
    have h := heval_eq t
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, h0, mul_zero, zero_mul] at h
    have hpos : (0 : ℝ) < (1 + t ^ 2) ^ (2 * N + 1) := by positivity
    linarith
  have hQ_ne_eval : ∀ t : ℝ, Q.eval t ≠ 0 := by
    intro t h0
    have h := heval_eq t
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, h0, mul_zero] at h
    have hpos : (0 : ℝ) < (1 + t ^ 2) ^ (2 * N + 1) := by positivity
    linarith
  have hP_even : Even P.natDegree := even_natDegree_of_eval_ne_zero P hP_ne_eval
  have hQ_even : Even Q.natDegree := even_natDegree_of_eval_ne_zero Q hQ_ne_eval
  have hP_deg_le : P.natDegree ≤ 2 * N + 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by linarith [H_natDegree_le N (a 0) ha0]) ?_)
    have := le_trans Polynomial.natDegree_mul_le (add_le_add (by simp : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1) (H_natDegree_le N (a 1) ha1))
    omega
  have hQ_deg_le : Q.natDegree ≤ 2 * N + 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by linarith [H_natDegree_le N (b 0) hb0]) ?_)
    have := le_trans Polynomial.natDegree_mul_le (add_le_add (by simp : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1) (H_natDegree_le N (b 1) hb1))
    omega
  have hP_le : P.natDegree ≤ 2 * N := by
    rcases hP_even with ⟨k, hk⟩; omega
  have hQ_le : Q.natDegree ≤ 2 * N := by
    rcases hQ_even with ⟨k, hk⟩; omega
  have hP_ne : P ≠ 0 := fun h0 => hP_ne_eval 0 (by simp [h0])
  have hQ_ne : Q ≠ 0 := fun h0 => hQ_ne_eval 0 (by simp [h0])
  have hC2_ne : (Polynomial.C (2 : ℝ)) ≠ 0 := by simp
  have hdeg_lhs : (Polynomial.C 2 * P * Q).natDegree = P.natDegree + Q.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hC2_ne hP_ne) hQ_ne,
      Polynomial.natDegree_mul hC2_ne hP_ne]
    simp
  have hdeg_rhs : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * N + 1)).natDegree = 4 * N + 2 := by
    rw [Polynomial.natDegree_pow]
    have h12 : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    rw [h12]
    ring
  have hdeg_eq := congr_arg Polynomial.natDegree hpoly_eq
  rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
  omega

end OMA.S_mo_481863.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481863.main) :=
  OMA.S_mo_481863.Proof.disproof_main
