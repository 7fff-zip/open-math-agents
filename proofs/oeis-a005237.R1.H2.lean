import OMAReductions.R_oeis_a005237_R1
import Mathlib

/-! Step H2 of reduction oeis-a005237.R1 (density zero, Erdős 1936).

The namespace `A005237DensityZero` below is copied unchanged from the merged proof
`proofs/oeis-a005237.lean` on main (credit @carterleffen). Its theorem
`A005237DensityZero.density_zero` is exactly this step. -/

namespace A005237DensityZero
open Finset Filter Real
open scoped BigOperators
private def gaussMoment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1 : ℝ) * gaussMoment n
private lemma gaussMoment_nonneg (n : ℕ) : 0 ≤ gaussMoment n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [gaussMoment]
    | 1 => simp [gaussMoment]
    | m + 2 =>
      simp only [gaussMoment]
      exact mul_nonneg (by positivity) (ih m (by omega))
private noncomputable def gaussE (P : Polynomial ℝ) : ℝ :=
  P.sum fun n c => c * gaussMoment n
private lemma gaussE_zero : gaussE 0 = 0 := by
  simp [gaussE]
private lemma gaussE_add (P Q : Polynomial ℝ) : gaussE (P + Q) = gaussE P + gaussE Q := by
  unfold gaussE
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)
private lemma gaussE_neg (P : Polynomial ℝ) : gaussE (-P) = -gaussE P := by
  have h := gaussE_add P (-P)
  rw [add_neg_cancel, gaussE_zero] at h
  linarith
private lemma gaussE_sub (P Q : Polynomial ℝ) : gaussE (P - Q) = gaussE P - gaussE Q := by
  rw [sub_eq_add_neg, gaussE_add, gaussE_neg, sub_eq_add_neg]
private lemma gaussE_monomial (n : ℕ) (a : ℝ) :
    gaussE (Polynomial.monomial n a) = a * gaussMoment n := by
  unfold gaussE
  rw [Polynomial.sum_monomial_index]
  simp
private lemma gaussE_C (a : ℝ) : gaussE (Polynomial.C a) = a := by
  rw [← Polynomial.monomial_zero_left, gaussE_monomial]
  simp [gaussMoment]
private lemma gaussE_C_mul (a : ℝ) (P : Polynomial ℝ) :
    gaussE (Polynomial.C a * P) = a * gaussE P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, gaussE_add, hP, hQ, gaussE_add, mul_add]
  | monomial n b =>
    rw [Polynomial.C_mul_monomial, gaussE_monomial, gaussE_monomial]
    ring
private lemma gaussE_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial ℝ) :
    gaussE (∑ i ∈ s, f i) = ∑ i ∈ s, gaussE (f i) := by
  induction s using Finset.induction with
  | empty => simp [gaussE_zero]
  | insert i s hi ih => rw [sum_insert hi, gaussE_add, ih, sum_insert hi]
private lemma gaussE_X_mul (P : Polynomial ℝ) :
    gaussE (Polynomial.X * P) = gaussE (Polynomial.derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [mul_add, gaussE_add, map_add, gaussE_add, hP, hQ]
  | monomial n a =>
    rw [Polynomial.X_mul_monomial, gaussE_monomial, Polynomial.derivative_monomial, gaussE_monomial]
    cases n with
    | zero => simp [gaussMoment]
    | succ m =>
      simp only [gaussMoment, Nat.cast_succ, Nat.add_sub_cancel]
      ring
private lemma gaussE_eq_sum_range (P : Polynomial ℝ) :
    gaussE P = ∑ r ∈ range (P.natDegree + 1), P.coeff r * gaussMoment r := by
  unfold gaussE
  rw [Polynomial.sum_over_range' _ _ (P.natDegree + 1) (Nat.lt_succ_self _)]
  simp
private noncomputable def hermite : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * hermite (n + 1) - Polynomial.C (n + 1 : ℝ) * hermite n
private lemma hermite_deriv (n : ℕ) :
    Polynomial.derivative (hermite (n + 1)) = Polynomial.C (n + 1 : ℝ) * hermite n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hermite]
    | 1 =>
      have h2 : hermite 2 = Polynomial.X * Polynomial.X - Polynomial.C 1 * 1 := by
        simp [hermite]
      rw [h2, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C_mul, Polynomial.derivative_one]
      simp [hermite]
      ring
    | k + 2 =>
      have hdef : hermite (k + 3) =
          Polynomial.X * hermite (k + 2) - Polynomial.C (k + 2 : ℝ) * hermite (k + 1) := by
        show hermite ((k + 1) + 2) = _
        simp only [hermite, Nat.cast_add, Nat.cast_one]
        rw [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring]
      have hdef2 : hermite (k + 2) =
          Polynomial.X * hermite (k + 1) - Polynomial.C (k + 1 : ℝ) * hermite k := rfl
      rw [hdef, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.derivative_C_mul, ih (k + 1) (by omega), ih k (by omega)]
      have hlin : Polynomial.X * (Polynomial.C ((k + 1 : ℕ) + 1 : ℝ) * hermite (k + 1)) -
          Polynomial.C (k + 2 : ℝ) * (Polynomial.C (k + 1 : ℝ) * hermite k) =
          Polynomial.C (k + 2 : ℝ) *
            (Polynomial.X * hermite (k + 1) - Polynomial.C (k + 1 : ℝ) * hermite k) := by
        rw [show ((k + 1 : ℕ) + 1 : ℝ) = (k : ℝ) + 2 by push_cast; ring]
        ring
      rw [add_sub_assoc, hlin, ← hdef2]
      have hC : (1 : Polynomial ℝ) + Polynomial.C (k + 2 : ℝ) =
          Polynomial.C (((k + 2 : ℕ) : ℝ) + 1) := by
        rw [← map_one Polynomial.C, ← map_add]
        congr 1; push_cast; ring
      calc hermite (k + 2) + Polynomial.C (k + 2 : ℝ) * hermite (k + 2)
          = (1 + Polynomial.C (k + 2 : ℝ)) * hermite (k + 2) := by ring
        _ = Polynomial.C (((k + 2 : ℕ) : ℝ) + 1) * hermite (k + 2) := by rw [hC]
private lemma gaussE_hermite (n : ℕ) : gaussE (hermite n) = if n = 0 then 1 else 0 := by
  match n with
  | 0 =>
    change gaussE (Polynomial.C 1) = 1
    exact gaussE_C 1
  | 1 =>
    have h1 : hermite 1 = Polynomial.X * 1 := by simp [hermite]
    rw [h1, gaussE_X_mul, Polynomial.derivative_one, gaussE_zero]
    simp
  | k + 2 =>
    have hdef : hermite (k + 2) =
        Polynomial.X * hermite (k + 1) - Polynomial.C (k + 1 : ℝ) * hermite k := rfl
    rw [hdef, gaussE_sub, gaussE_X_mul, hermite_deriv, gaussE_C_mul]
    simp
private lemma gaussE_hermite_mul (m n : ℕ) :
    gaussE (hermite m * hermite n) = if m = n then (m.factorial : ℝ) else 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    match m with
    | 0 =>
      simp only [hermite, one_mul, Nat.factorial_zero, Nat.cast_one]
      rw [gaussE_hermite]
      by_cases hn : n = 0 <;> simp [hn, eq_comm]
    | 1 =>
      simp only [hermite]
      rw [gaussE_X_mul]
      cases n with
      | zero =>
        simp [hermite, gaussE_zero]
      | succ k =>
        rw [hermite_deriv, gaussE_C_mul, gaussE_hermite]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
    | k + 2 =>
      have hdef : hermite (k + 2) =
          Polynomial.X * hermite (k + 1) - Polynomial.C (k + 1 : ℝ) * hermite k := rfl
      rw [hdef, sub_mul, gaussE_sub, mul_assoc, gaussE_X_mul, Polynomial.derivative_mul,
        hermite_deriv, gaussE_add, mul_assoc, gaussE_C_mul]
      have hcancel : (k + 1 : ℝ) * gaussE (hermite k * hermite n) +
          gaussE (hermite (k + 1) * Polynomial.derivative (hermite n)) -
          (k + 1 : ℝ) * gaussE (hermite k * hermite n) =
          gaussE (hermite (k + 1) * Polynomial.derivative (hermite n)) := by ring
      rw [hcancel]
      cases n with
      | zero =>
        simp [hermite, gaussE_zero]
      | succ j =>
        rw [hermite_deriv, mul_left_comm, gaussE_C_mul, ih (k + 1) (by omega) j]
        by_cases hkj : k + 1 = j
        · subst hkj
          simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        · have hne : k + 2 ≠ j + 1 := by omega
          simp [hkj, hne]
private lemma hermite_eval_zero_step (k : ℕ) :
    (hermite (2 * (k + 1))).eval 0 = -(2 * k + 1 : ℝ) * (hermite (2 * k)).eval 0 := by
  have hdef : hermite (2 * (k + 1)) =
      Polynomial.X * hermite (2 * k + 1) - Polynomial.C (2 * k + 1 : ℝ) * hermite (2 * k) := by
    have : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [this]
    simp only [hermite, Nat.cast_mul, Nat.cast_ofNat]
  rw [hdef, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
    Polynomial.eval_mul, Polynomial.eval_C, zero_sub]
  ring
private lemma hermite_zero_weight_ge (k : ℕ) :
    (1 : ℝ) / (2 * k + 1 : ℝ) ≤ ((hermite (2 * k)).eval 0) ^ 2 / ((2 * k).factorial : ℝ) := by
  induction k with
  | zero =>
    simp [hermite]
  | succ k ih =>
    rw [hermite_eval_zero_step]
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        (2 * k + 2 : ℝ) * (2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hpos1 : (0 : ℝ) < 2 * k + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * k + 2 := by positivity
    have hpos3 : (0 : ℝ) < 2 * (k + 1 : ℕ) + 1 := by positivity
    have hposf : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    have hstep : (-(2 * k + 1 : ℝ) * (hermite (2 * k)).eval 0) ^ 2 /
        ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ)) =
        ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) *
          (((hermite (2 * k)).eval 0) ^ 2 / ((2 * k).factorial : ℝ)) := by
      field_simp
    rw [hstep]
    have h1 : (1 : ℝ) / (2 * k + 2 : ℝ) ≤
        ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) *
          (((hermite (2 * k)).eval 0) ^ 2 / ((2 * k).factorial : ℝ)) := by
      calc (1 : ℝ) / (2 * k + 2 : ℝ)
          = ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) * (1 / (2 * k + 1 : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)
    have h2 : (1 : ℝ) / (2 * (k + 1 : ℕ) + 1 : ℝ) ≤ 1 / (2 * k + 2 : ℝ) := by
      apply one_div_le_one_div_of_le hpos2
      push_cast
      linarith
    exact h2.trans h1
private lemma sum_odd_inv_unbounded (B : ℝ) :
    ∃ M : ℕ, B < ∑ k ∈ range M, (1 : ℝ) / (2 * k + 1 : ℝ) := by
  by_contra h
  push Not at h
  apply Real.not_summable_one_div_natCast
  refine summable_of_sum_le (c := 2 * max B 0 + 1)
    (fun k => div_nonneg zero_le_one (Nat.cast_nonneg k)) fun s => ?_
  let M := s.sup id + 1
  have hsub : s ⊆ range M := fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
  have h1 : ∑ k ∈ s, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ range M, (1 : ℝ) / (k : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ k ∈ range M, (1 : ℝ) / (k : ℝ) ≤
      2 * ∑ k ∈ range M, (1 : ℝ) / (2 * k + 1 : ℝ) := by
    rw [mul_sum]
    cases M with
    | zero => simp
    | succ m =>
      rw [sum_range_succ', sum_range_succ]
      simp only [Nat.cast_zero, div_zero, add_zero]
      have hterm : ∑ k ∈ range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          ∑ k ∈ range m, 2 * ((1 : ℝ) / (2 * k + 1 : ℝ)) := by
        refine sum_le_sum fun k _ => ?_
        have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < 2 * k + 1 := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
        push_cast; linarith
      have hlast : (0 : ℝ) ≤ 2 * ((1 : ℝ) / (2 * m + 1 : ℝ)) := by positivity
      linarith
  have hB := h M
  have hmax : B ≤ max B 0 := le_max_left B 0
  linarith
private lemma exists_barrier_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Polynomial ℝ) (δ : ℝ),
      0 < δ ∧ (∀ x : ℝ, 0 ≤ P.eval x) ∧ (∀ x : ℝ, |x| ≤ δ → 1 ≤ P.eval x) ∧ gaussE P < ε := by
  obtain ⟨M, hM⟩ := sum_odd_inv_unbounded (2 / ε)
  let c : ℕ → ℝ := fun k => (hermite (2 * k)).eval 0 / ((2 * k).factorial : ℝ)
  let Q : Polynomial ℝ := ∑ k ∈ range M, Polynomial.C (c k) * hermite (2 * k)
  let S : ℝ := Q.eval 0
  have hS_eq : S = ∑ k ∈ range M,
      ((hermite (2 * k)).eval 0) ^ 2 / ((2 * k).factorial : ℝ) := by
    simp only [S, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, c]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hS_gt : 2 / ε < S := by
    have h2 : ∑ k ∈ range M, (1 : ℝ) / (2 * k + 1 : ℝ) ≤ S := by
      rw [hS_eq]
      exact sum_le_sum fun k _ => hermite_zero_weight_ge k
    linarith
  have hS_pos : 0 < S := lt_trans (by positivity) hS_gt
  have hEQ2 : gaussE (Q * Q) = S := by
    simp only [Q, sum_mul, mul_sum, gaussE_sum]
    rw [hS_eq]
    refine sum_congr rfl fun k hk => ?_
    have hinner : ∑ i ∈ range M,
        gaussE (Polynomial.C (c i) * hermite (2 * i) * (Polynomial.C (c k) * hermite (2 * k))) =
        c k * c k * ((2 * k).factorial : ℝ) := by
      have hterm : ∀ i ∈ range M,
          gaussE (Polynomial.C (c i) * hermite (2 * i) * (Polynomial.C (c k) * hermite (2 * k))) =
          if i = k then c k * c k * ((2 * k).factorial : ℝ) else 0 := by
        intro i _
        have hmul : Polynomial.C (c i) * hermite (2 * i) * (Polynomial.C (c k) * hermite (2 * k)) =
            Polynomial.C (c i * c k) * (hermite (2 * i) * hermite (2 * k)) := by
          rw [map_mul]; ring
        rw [hmul, gaussE_C_mul, gaussE_hermite_mul]
        by_cases hik : i = k
        · subst hik; simp [mul_assoc]
        · have : 2 * i ≠ 2 * k := by omega
          simp [hik, this]
      rw [sum_congr rfl hterm, sum_ite_eq' _ k, if_pos hk]
    rw [hinner]
    simp only [c]
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  let P : Polynomial ℝ := Polynomial.C (2 / S ^ 2) * (Q * Q)
  have hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x := by
    intro x
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have hP_zero : P.eval 0 = 2 := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C]
    change (2 / S ^ 2) * (S * S) = 2
    field_simp [hS_pos.ne']
  have hcont : Continuous (fun x : ℝ => P.eval x) := P.continuous
  have hnhds : ∀ᶠ x in nhds (0 : ℝ), 1 < P.eval x := by
    have hlt : (1 : ℝ) < P.eval 0 := by linarith
    exact hcont.continuousAt.eventually (lt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr_pos, hr⟩ := hnhds
  refine ⟨P, r / 2, by positivity, hP_nonneg, ?_, ?_⟩
  · intro x hx
    have hdist : dist x 0 < r := by
      rw [dist_eq, sub_zero]
      linarith
    exact le_of_lt (hr hdist)
  · simp only [P, gaussE_C_mul, hEQ2]
    have : (2 / S ^ 2) * S = 2 / S := by field_simp [hS_pos.ne']
    rw [this, div_lt_iff₀ hS_pos]
    have := (div_lt_iff₀ hε).mp hS_gt
    linarith
private def oddSmallPrimes (y : ℕ) : Finset ℕ :=
  (Icc 3 y).filter Nat.Prime
private lemma sum_inv_sq_le_two_sub {N : ℕ} (hN : 1 ≤ N) :
    ∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp; norm_num
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hIcc : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hih := ih hk1
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hp2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        rw [div_sub_div _ _ hp1.ne' hp2.ne', one_mul, mul_one]
        have hnum : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hnum]
        apply one_div_le_one_div_of_le (by positivity)
        have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      linarith
private lemma sum_oddSmallPrimes_inv_unbounded (B : ℝ) :
    ∃ y : ℕ, B < ∑ p ∈ oddSmallPrimes y, (1 : ℝ) / (p : ℝ) := by
  by_contra h
  push Not at h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := max B 0 + 1 / 2)
    (fun p => div_nonneg zero_le_one (Nat.cast_nonneg (p : ℕ))) fun F => ?_
  let y := F.sup (fun p : Nat.Primes => (p : ℕ))
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := Subtype.val_injective
  have hsub : F.image (fun p : Nat.Primes => (p : ℕ)) ⊆ insert 2 (oddSmallPrimes y) := by
    intro q hq
    rcases mem_image.mp hq with ⟨p, hpF, rfl⟩
    by_cases h2 : (p : ℕ) = 2
    · exact mem_insert.mpr (Or.inl h2)
    · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, p.2⟩))
      · have := p.2.two_le; omega
      · exact le_sup (f := fun r : Nat.Primes => (r : ℕ)) hpF
  have hnot2 : 2 ∉ oddSmallPrimes y := by simp [oddSmallPrimes]
  calc ∑ p ∈ F, (1 : ℝ) / ((p : ℕ) : ℝ)
      = ∑ q ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (q : ℝ) :=
        (sum_image (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
          (fun _ _ _ _ heq => hinj heq)).symm
    _ ≤ ∑ q ∈ insert 2 (oddSmallPrimes y), (1 : ℝ) / (q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 1 / 2 + ∑ q ∈ oddSmallPrimes y, (1 : ℝ) / (q : ℝ) := by
        rw [sum_insert hnot2]; norm_num
    _ ≤ max B 0 + 1 / 2 := by
        have h1 := h y
        have h2 : B ≤ max B 0 := le_max_left B 0
        linarith
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private def v2d (k : ℕ) : ℕ := padicValNat 2 k.divisors.card
private def sqWeight (k : ℕ) : ℕ :=
  ∑ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p), k.factorization p
private def omegaSmall (y k : ℕ) : ℕ :=
  ((oddSmallPrimes y).filter (· ∣ k)).card
private lemma padicValNat_two_succ_le (e : ℕ) : padicValNat 2 (e + 1) ≤ e := by
  have hdvd : 2 ^ padicValNat 2 (e + 1) ∣ e + 1 := pow_padicValNat_dvd
  have hle : 2 ^ padicValNat 2 (e + 1) ≤ e + 1 := Nat.le_of_dvd (Nat.succ_pos e) hdvd
  have hpow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      omega
  have := hpow (padicValNat 2 (e + 1))
  omega
private lemma padicValNat_two_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, padicValNat.mul]
    · rw [ih (fun i hi => hf i (mem_insert_of_mem hi))]
    · exact hf a (mem_insert_self a s)
    · exact prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)
private lemma v2d_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    v2d k = ∑ p ∈ k.primeFactors, padicValNat 2 (k.factorization p + 1) := by
  unfold v2d
  rw [Nat.card_divisors (by omega)]
  exact padicValNat_two_prod _ _ (fun _ _ => Nat.succ_ne_zero _)
private lemma large_primeFactors_card_le {k y K : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y)
    (hbound : k < y ^ (K + 1)) :
    (k.primeFactors.filter (fun p => y < p)).card ≤ K := by
  let L := k.primeFactors.filter (fun p => y < p)
  change L.card ≤ K
  by_cases hL : L.card = 0
  · omega
  · have hprod_gt : y ^ L.card < ∏ p ∈ L, p := by
      have h1 : ∏ _p ∈ L, y < ∏ p ∈ L, p :=
        prod_lt_prod_of_nonempty (fun _ _ => by omega)
          (fun p hp => (mem_filter.mp hp).2) (card_pos.mp (Nat.pos_of_ne_zero hL))
      simpa [prod_const] using h1
    have hprod_le : ∏ p ∈ L, p ≤ k := by
      have hsub : L ⊆ k.primeFactors := filter_subset _ _
      calc ∏ p ∈ L, p
          ≤ ∏ p ∈ k.primeFactors, p := by
            apply prod_le_prod_of_subset_of_one_le' hsub
            intro p hp _
            exact (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ ∏ p ∈ k.primeFactors, p ^ (k.factorization p) := by
            refine prod_le_prod' fun p hp => ?_
            have hge : 1 ≤ k.factorization p := by
              have hne : k.factorization p ≠ 0 :=
                Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hp)
              omega
            exact Nat.le_self_pow (by omega) p
        _ = k := Nat.prod_factorization_pow_eq_self (by omega)
    have hlt : y ^ L.card < y ^ (K + 1) := lt_of_lt_of_le hprod_gt (hprod_le.trans_lt hbound).le
    have hy2 : 1 < y := by
      by_contra h
      have hy1 : y = 1 := by omega
      subst hy1
      simp at hbound
      omega
    have : L.card < K + 1 := (Nat.pow_lt_pow_iff_right hy2).mp hlt
    omega
private lemma abs_v2d_sub_omegaSmall_le {k y K : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y)
    (hbound : k < y ^ (K + 1)) :
    |(v2d k : ℝ) - (omegaSmall y k : ℝ)| ≤ 1 + (K : ℝ) + (sqWeight k : ℝ) := by
  let Sgood := k.primeFactors.filter (fun p => 3 ≤ p ∧ p ≤ y ∧ k.factorization p = 1)
  have hSgood_le_v2d : Sgood.card ≤ v2d k := by
    rw [v2d_eq_sum hk]
    calc Sgood.card
        = ∑ p ∈ Sgood, 1 := by simp
      _ = ∑ p ∈ Sgood, padicValNat 2 (k.factorization p + 1) := by
          refine sum_congr rfl fun p hp => ?_
          rw [(mem_filter.mp hp).2.2.2]
          norm_num
      _ ≤ ∑ p ∈ k.primeFactors, padicValNat 2 (k.factorization p + 1) :=
          sum_le_sum_of_subset (filter_subset _ _)
  have hSgood_le_omega : Sgood.card ≤ omegaSmall y k := by
    refine card_le_card fun p hp => ?_
    rw [mem_filter] at hp
    have hp' := Nat.mem_primeFactors.mp hp.1
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.2.1, hp.2.2.1⟩, hp'.1⟩, hp'.2.1⟩
  have hv2d_le : v2d k ≤ Sgood.card + 1 + K + sqWeight k := by
    rw [v2d_eq_sum hk, ← sum_filter_add_sum_filter_not k.primeFactors
      (fun p => 3 ≤ p ∧ p ≤ y ∧ k.factorization p = 1)]
    have hgood_sum : ∑ p ∈ Sgood, padicValNat 2 (k.factorization p + 1) = Sgood.card := by
      calc ∑ p ∈ Sgood, padicValNat 2 (k.factorization p + 1)
          = ∑ _p ∈ Sgood, 1 := by
            refine sum_congr rfl fun p hp => ?_
            rw [(mem_filter.mp hp).2.2.2]; norm_num
        _ = Sgood.card := by simp
    change (∑ p ∈ Sgood, padicValNat 2 (k.factorization p + 1)) +
      (∑ p ∈ k.primeFactors.filter (fun p => ¬ (3 ≤ p ∧ p ≤ y ∧ k.factorization p = 1)),
        padicValNat 2 (k.factorization p + 1)) ≤ Sgood.card + 1 + K + sqWeight k
    rw [hgood_sum]
    let R := k.primeFactors.filter (fun p => ¬ (3 ≤ p ∧ p ≤ y ∧ k.factorization p = 1))
    let R2 := k.primeFactors.filter (fun p => 2 ≤ k.factorization p)
    let Rlarge := k.primeFactors.filter (fun p => y < p)
    have hR_sub : R ⊆ ({2} ∪ Rlarge) ∪ R2 := by
      intro p hp
      rw [mem_filter] at hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp.1
      have hf_pos : 1 ≤ k.factorization p := by
        have hne : k.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hp.1)
        omega
      by_cases hf2 : 2 ≤ k.factorization p
      · exact mem_union_right _ (mem_filter.mpr ⟨hp.1, hf2⟩)
      · have hf1 : k.factorization p = 1 := by omega
        by_cases hp2 : p = 2
        · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr hp2))
        · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
          have hpy : y < p := by by_contra hle; exact hp.2 ⟨hp3, by omega, hf1⟩
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp.1, hpy⟩))
    have hR_bound : ∑ p ∈ R, padicValNat 2 (k.factorization p + 1) ≤ 1 + K + sqWeight k := by
      let R1 := R.filter (fun p => k.factorization p = 1)
      let Rge := R.filter (fun p => ¬ k.factorization p = 1)
      rw [← sum_filter_add_sum_filter_not R (fun p => k.factorization p = 1)]
      have h1_sub : R1 ⊆ {2} ∪ Rlarge := by
        intro p hp
        rw [mem_filter] at hp
        have hmem := hR_sub hp.1
        rcases mem_union.mp hmem with h | h
        · exact h
        · rw [mem_filter] at h; omega
      have h1_le : ∑ p ∈ R1, padicValNat 2 (k.factorization p + 1) ≤ 1 + K := by
        calc ∑ p ∈ R1, padicValNat 2 (k.factorization p + 1)
            = ∑ _p ∈ R1, 1 := by
              refine sum_congr rfl fun p hp => ?_
              rw [(mem_filter.mp hp).2]; norm_num
          _ = R1.card := by simp
          _ ≤ ({2} ∪ Rlarge).card := card_le_card h1_sub
          _ ≤ ({2} : Finset ℕ).card + Rlarge.card := card_union_le _ _
          _ ≤ 1 + K := by
              simp only [card_singleton]
              exact Nat.add_le_add_left (large_primeFactors_card_le hk hy hbound) 1
      have hge_sub : Rge ⊆ R2 := by
        intro p hp
        rw [mem_filter] at hp
        have hp_pf : p ∈ k.primeFactors := (mem_filter.mp hp.1).1
        have hf_pos : 1 ≤ k.factorization p := by
          have hne : k.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hp_pf)
          omega
        exact mem_filter.mpr ⟨hp_pf, by omega⟩
      have hge_le : ∑ p ∈ Rge, padicValNat 2 (k.factorization p + 1) ≤ sqWeight k := by
        calc ∑ p ∈ Rge, padicValNat 2 (k.factorization p + 1)
            ≤ ∑ p ∈ Rge, k.factorization p :=
              sum_le_sum fun p _ => padicValNat_two_succ_le _
          _ ≤ ∑ p ∈ R2, k.factorization p := sum_le_sum_of_subset hge_sub
          _ = sqWeight k := rfl
      exact Nat.add_le_add h1_le hge_le
    change Sgood.card + ∑ p ∈ R, padicValNat 2 (k.factorization p + 1) ≤ Sgood.card + 1 + K + sqWeight k
    omega
  have homega_le : omegaSmall y k ≤ Sgood.card + sqWeight k := by
    let Om := (oddSmallPrimes y).filter (· ∣ k)
    have hsub : Om ⊆ Sgood ∪ k.primeFactors.filter (fun p => 2 ≤ k.factorization p) := by
      intro p hp
      rw [mem_filter] at hp
      dsimp only [oddSmallPrimes] at hp
      rw [mem_filter, mem_Icc] at hp
      have hpf : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
      have hf_pos : 1 ≤ k.factorization p := by
        have hne : k.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hpf)
        omega
      by_cases hf2 : 2 ≤ k.factorization p
      · exact mem_union_right _ (mem_filter.mpr ⟨hpf, hf2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hpf, hp.1.1.1, hp.1.1.2, by omega⟩)
    have hR2_card : (k.primeFactors.filter (fun p => 2 ≤ k.factorization p)).card ≤ sqWeight k := by
      calc (k.primeFactors.filter (fun p => 2 ≤ k.factorization p)).card
          = ∑ _p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p), 1 := by simp
        _ ≤ ∑ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p), k.factorization p := by
            refine sum_le_sum fun p hp => ?_
            have := (mem_filter.mp hp).2; omega
    calc omegaSmall y k = Om.card := rfl
      _ ≤ (Sgood ∪ k.primeFactors.filter (fun p => 2 ≤ k.factorization p)).card :=
          card_le_card hsub
      _ ≤ Sgood.card + (k.primeFactors.filter (fun p => 2 ≤ k.factorization p)).card :=
          card_union_le _ _
      _ ≤ Sgood.card + sqWeight k := Nat.add_le_add_left hR2_card _
  rw [abs_le]
  have h1 : (Sgood.card : ℝ) ≤ v2d k := by exact_mod_cast hSgood_le_v2d
  have h2 : (Sgood.card : ℝ) ≤ omegaSmall y k := by exact_mod_cast hSgood_le_omega
  have h3 : (v2d k : ℝ) ≤ Sgood.card + 1 + K + sqWeight k := by exact_mod_cast hv2d_le
  have h4 : (omegaSmall y k : ℝ) ≤ Sgood.card + sqWeight k := by exact_mod_cast homega_le
  constructor <;> linarith
private lemma card_Icc_dvd_le (M d : ℕ) (hd : 1 ≤ d) :
    (((Icc 1 M).filter (fun k => d ∣ k)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
  have hnat : ((Icc 1 M).filter (fun k => d ∣ k)).card ≤ M / d := by
    let f : ℕ → ℕ := fun k => k / d
    have hsub : ((Icc 1 M).filter (fun k => d ∣ k)).image f ⊆ Icc 1 (M / d) := by
      intro q hq
      rcases mem_image.mp hq with ⟨k, hk, rfl⟩
      rw [mem_filter, mem_Icc] at hk
      rw [mem_Icc]
      constructor
      · have hkd : d ≤ k := Nat.le_of_dvd (by omega) hk.2
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      · exact Nat.div_le_div_right hk.1.2
    have hinj : Set.InjOn f ((Icc 1 M).filter (fun k => d ∣ k)) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_filter] at ha hb
      calc a = d * (a / d) := (Nat.mul_div_cancel' ha.2).symm
        _ = d * (b / d) := by rw [show a / d = b / d from hab]
        _ = b := Nat.mul_div_cancel' hb.2
    calc ((Icc 1 M).filter (fun k => d ∣ k)).card
        = (((Icc 1 M).filter (fun k => d ∣ k)).image f).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 (M / d)).card := card_le_card hsub
      _ = M / d := by simp
  have h1 : (((Icc 1 M).filter (fun k => d ∣ k)).card : ℝ) ≤ ((M / d : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h2 : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
    exact_mod_cast Nat.div_mul_le_self M d
  exact h1.trans h2
private lemma sum_geom_ge_two_le (M p : ℕ) (hp : 2 ≤ p) :
    ∑ j ∈ Icc 2 M, (1 : ℝ) / (p : ℝ) ^ j ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have htel : ((p : ℝ) - 1) * ∑ j ∈ Icc 2 M, (1 : ℝ) / (p : ℝ) ^ j ≤ 1 / (p : ℝ) := by
    rw [mul_sum]
    have hterm : ∀ j ∈ Icc 2 M,
        ((p : ℝ) - 1) * (1 / (p : ℝ) ^ j) = 1 / (p : ℝ) ^ (j - 1) - 1 / (p : ℝ) ^ j := by
      intro j hj
      rw [mem_Icc] at hj
      have hj1 : j = (j - 1) + 1 := by omega
      have hpow : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
        conv_lhs => rw [hj1, pow_succ]
      rw [hpow]
      have : (p : ℝ) ^ (j - 1) ≠ 0 := by positivity
      field_simp
    rw [sum_congr rfl hterm]
    by_cases hM2 : 2 ≤ M
    · have hsum_eq : ∀ n : ℕ, 2 ≤ n →
          ∑ j ∈ Icc 2 n, (1 / (p : ℝ) ^ (j - 1) - 1 / (p : ℝ) ^ j) =
          1 / (p : ℝ) - 1 / (p : ℝ) ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 1
          · subst hr; simp
          · have hr2 : 2 ≤ r := by omega
            have hIcc' : Icc 2 (r + 1) = insert (r + 1) (Icc 2 r) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc', sum_insert (by simp), ihr hr2]
            simp only [Nat.add_sub_cancel]
            ring
      rw [hsum_eq M hM2]
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ M := by positivity
      linarith
    · have hempty : Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, sum_empty]
      positivity
  have hdiv := (le_div_iff₀' hpm1).mpr htel
  have heq : (1 / (p : ℝ)) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
    field_simp
    ring
  linarith
private lemma sum_sqWeight_le (M : ℕ) :
    ∑ k ∈ Icc 1 M, (sqWeight k : ℝ) ≤ 2 * (M : ℝ) := by
  have hpoint : ∀ k ∈ Icc 1 M,
      sqWeight k ≤ 2 * ∑ p ∈ Icc 2 M,
        ((Icc 2 M).filter (fun j => p ^ j ∣ k)).card := by
    intro k hk
    rw [mem_Icc] at hk
    unfold sqWeight
    rw [mul_sum]
    have hsub : k.primeFactors.filter (fun p => 2 ≤ k.factorization p) ⊆ Icc 2 M := by
      intro p hp
      rw [mem_filter] at hp
      have hp' := Nat.mem_primeFactors.mp hp.1
      exact mem_Icc.mpr ⟨hp'.1.two_le, (Nat.le_of_dvd (by omega) hp'.2.1).trans hk.2⟩
    calc ∑ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p), k.factorization p
        ≤ ∑ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p),
            2 * ((Icc 2 M).filter (fun j => p ^ j ∣ k)).card := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp.1
          set e := k.factorization p
          have he2 : 2 ≤ e := hp.2
          have he_le : e ≤ M := by
            have hpe : p ^ e ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
            have h2e : e ≤ 2 ^ e := Nat.le_of_lt Nat.lt_two_pow_self
            have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp_prime.two_le e
            omega
          have hsub_j : Icc 2 e ⊆ (Icc 2 M).filter (fun j => p ^ j ∣ k) := by
            intro j hj
            rw [mem_Icc] at hj
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj.1, hj.2.trans he_le⟩, ?_⟩
            exact (Nat.pow_dvd_pow p hj.2).trans (Nat.ordProj_dvd k p)
          have hcard : e - 1 ≤ ((Icc 2 M).filter (fun j => p ^ j ∣ k)).card := by
            have := card_le_card hsub_j
            simp only [Nat.card_Icc] at this
            omega
          omega
      _ ≤ ∑ p ∈ Icc 2 M, 2 * ((Icc 2 M).filter (fun j => p ^ j ∣ k)).card :=
          sum_le_sum_of_subset hsub
  have h1 : ∑ k ∈ Icc 1 M, (sqWeight k : ℝ) ≤
      2 * ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M,
        (((Icc 1 M).filter (fun k => p ^ j ∣ k)).card : ℝ) := by
    have hnat : ∑ k ∈ Icc 1 M, sqWeight k ≤
        2 * ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M,
          ((Icc 1 M).filter (fun k => p ^ j ∣ k)).card := by
      calc ∑ k ∈ Icc 1 M, sqWeight k
          ≤ ∑ k ∈ Icc 1 M, 2 * ∑ p ∈ Icc 2 M,
              ((Icc 2 M).filter (fun j => p ^ j ∣ k)).card :=
            sum_le_sum hpoint
        _ = 2 * ∑ k ∈ Icc 1 M, ∑ p ∈ Icc 2 M,
              ∑ j ∈ Icc 2 M, (if p ^ j ∣ k then 1 else 0) := by
            rw [← mul_sum]
            congr 1
            refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
            simp
        _ = 2 * ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M,
              ∑ k ∈ Icc 1 M, (if p ^ j ∣ k then 1 else 0) := by
            congr 1
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_comm
        _ = 2 * ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M,
              ((Icc 1 M).filter (fun k => p ^ j ∣ k)).card := by
            congr 1
            refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
            simp
    exact_mod_cast hnat
  have h2 : ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M,
      (((Icc 1 M).filter (fun k => p ^ j ∣ k)).card : ℝ) ≤ (M : ℝ) := by
    calc ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M,
            (((Icc 1 M).filter (fun k => p ^ j ∣ k)).card : ℝ)
        ≤ ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M, (M : ℝ) / ((p : ℝ) ^ j) := by
          refine sum_le_sum fun p hp => sum_le_sum fun j _ => ?_
          rw [mem_Icc] at hp
          have hd : 1 ≤ p ^ j := Nat.one_le_pow j p (by omega)
          simpa [Nat.cast_pow] using card_Icc_dvd_le M (p ^ j) hd
      _ = (M : ℝ) * ∑ p ∈ Icc 2 M, ∑ j ∈ Icc 2 M, (1 : ℝ) / ((p : ℝ) ^ j) := by
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
      _ ≤ (M : ℝ) * ∑ p ∈ Icc 2 M, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
          exact sum_geom_ge_two_le M p (mem_Icc.mp hp).1
      _ ≤ (M : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          induction M with
          | zero => simp
          | succ m _ =>
            by_cases hm : m = 0
            · subst hm; simp
            · have htel : ∀ n : ℕ, 2 ≤ n →
                  ∑ p ∈ Icc 2 n, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) = 1 - 1 / (n : ℝ) := by
                intro n hn
                induction n with
                | zero => omega
                | succ r ihr =>
                  by_cases hr : r = 1
                  · subst hr; norm_num
                  · have hIcc : Icc 2 (r + 1) = insert (r + 1) (Icc 2 r) := by
                      ext x; simp only [mem_Icc, mem_insert]; omega
                    rw [hIcc, sum_insert (by simp), ihr (by omega)]
                    push_cast
                    ring
              rw [htel (m + 1) (by omega)]
              have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
              linarith
      _ = (M : ℝ) := mul_one _
  linarith
private def xi (p n : ℕ) : ℝ :=
  (if p ∣ n then (1 : ℝ) else 0) - (if p ∣ n + 1 then (1 : ℝ) else 0)
private lemma abs_xi_le_one (p n : ℕ) : |xi p n| ≤ 1 := by
  unfold xi
  split_ifs <;> norm_num
private lemma xi_mod_eq {p a b : ℕ} (h : a % p = b % p) : xi p a = xi p b := by
  unfold xi
  have h1 : p ∣ a ↔ p ∣ b := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]
  have h2 : p ∣ a + 1 ↔ p ∣ b + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod a 1 p, Nat.add_mod b 1 p, h]
  simp only [h1, h2]
private lemma period_sum_range {g : ℕ → ℝ} {Q : ℕ} (hper : ∀ n, g (n + Q) = g n) :
    ∀ q : ℕ, ∑ n ∈ range (q * Q), g (n + 1) = (q : ℝ) * ∑ a ∈ range Q, g a := by
  have hshift : ∑ a ∈ range Q, g (a + 1) = ∑ a ∈ range Q, g a := by
    cases Q with
    | zero => simp
    | succ m =>
      rw [sum_range_succ, sum_range_succ']
      have h0 : g (m + 1) = g 0 := by simpa using hper 0
      rw [h0]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have hblock : ∑ x ∈ range Q, g (q * Q + x + 1) = ∑ a ∈ range Q, g (a + 1) := by
      refine sum_congr rfl fun x _ => ?_
      have hmul : ∀ t m : ℕ, g (t * Q + m) = g m := by
        intro t m
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.succ_mul, add_assoc, add_comm Q m, ← add_assoc, hper, iht]
      simpa [add_assoc] using hmul q (x + 1)
    rw [hblock, hshift]
    push_cast
    ring
private lemma period_avg_approx {g : ℕ → ℝ} {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (hper : ∀ n, g (n + Q) = g n) (hbdd : ∀ n, |g n| ≤ 1) :
    |(∑ n ∈ Icc 1 N, g n) / (N : ℝ) - (∑ a ∈ range Q, g a) / (Q : ℝ)| ≤
      2 * (Q : ℝ) / (N : ℝ) := by
  have hIcc : ∑ n ∈ Icc 1 N, g n = ∑ n ∈ range N, g (n + 1) := by
    refine sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [mem_Icc] at hn; rw [mem_range]; omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      dsimp only at hab; omega
    · intro k hk
      simp only [mem_coe, mem_range] at hk
      exact ⟨k + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
    · intro n hn; rw [mem_Icc] at hn; congr 1; omega
  rw [hIcc]
  let q := N / Q
  let r := N % Q
  have hN_eq : N = q * Q + r := by
    dsimp only [q, r]
    rw [mul_comm]
    exact (Nat.div_add_mod N Q).symm
  have hr_lt : r < Q := Nat.mod_lt N hQ
  have hsplit : ∑ n ∈ range N, g (n + 1) =
      (q : ℝ) * (∑ a ∈ range Q, g a) + ∑ j ∈ range r, g (q * Q + j + 1) := by
    conv_lhs => rw [hN_eq]
    rw [sum_range_add, period_sum_range hper q]
  rw [hsplit]
  set S := ∑ a ∈ range Q, g a
  set R := ∑ j ∈ range r, g (q * Q + j + 1)
  have hS_le : |S| ≤ (Q : ℝ) := by
    calc |S| ≤ ∑ a ∈ range Q, |g a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ range Q, (1 : ℝ) := sum_le_sum fun a _ => hbdd a
      _ = (Q : ℝ) := by simp
  have hR_le : |R| ≤ (Q : ℝ) := by
    calc |R| ≤ ∑ j ∈ range r, |g (q * Q + j + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range r, (1 : ℝ) := sum_le_sum fun j _ => hbdd _
      _ = (r : ℝ) := by simp
      _ ≤ (Q : ℝ) := by exact_mod_cast hr_lt.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hN_cast : (N : ℝ) = (q : ℝ) * (Q : ℝ) + (r : ℝ) := by exact_mod_cast hN_eq
  have hdiff : ((q : ℝ) * S + R) / (N : ℝ) - S / (Q : ℝ) =
      R / (N : ℝ) - ((r : ℝ) / ((N : ℝ) * (Q : ℝ))) * S := by
    field_simp
    rw [hN_cast]
    ring
  rw [hdiff]
  have hr_le : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr_lt.le
  calc |R / (N : ℝ) - ((r : ℝ) / ((N : ℝ) * (Q : ℝ))) * S|
      ≤ |R / (N : ℝ)| + |((r : ℝ) / ((N : ℝ) * (Q : ℝ))) * S| := abs_sub _ _
    _ = |R| / (N : ℝ) + ((r : ℝ) / ((N : ℝ) * (Q : ℝ))) * |S| := by
        rw [abs_div, abs_of_pos hN_pos, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) / ((N : ℝ) * (Q : ℝ)))]
    _ ≤ (Q : ℝ) / (N : ℝ) + ((Q : ℝ) / ((N : ℝ) * (Q : ℝ))) * (Q : ℝ) := by
        gcongr
    _ = 2 * (Q : ℝ) / (N : ℝ) := by
        field_simp
        ring
private lemma sum_range_prod_crt {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (h : ℕ → ℕ → ℝ) (hmod : ∀ p ∈ T, ∀ a b, a % p = b % p → h p a = h p b) :
    (∑ a ∈ range (∏ p ∈ T, p), ∏ p ∈ T, h p a) =
      ∏ p ∈ T, ∑ a ∈ range p, h p a := by
  induction T using Finset.induction with
  | empty => simp
  | insert p T hpT ih =>
    have hp : p.Prime := hT p (mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hmod' : ∀ q ∈ T, ∀ a b, a % q = b % q → h q a = h q b :=
      fun q hq => hmod q (mem_insert_of_mem hq)
    set M := ∏ q ∈ T, q
    have hM_pos : 0 < M := prod_pos fun q hq => (hT' q hq).pos
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hT' q hq)).mpr (fun heq => hpT (heq ▸ hq))
    rw [prod_insert hpT, prod_insert hpT]
    let φ : ℕ → ℕ × ℕ := fun a => (a % p, a % M)
    have hmap : ∀ a ∈ range (p * M), φ a ∈ range p ×ˢ range M := by
      intro a _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt a hp.pos),
        mem_range.mpr (Nat.mod_lt a hM_pos)⟩
    have hinj : Set.InjOn φ (range (p * M)) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_range] at ha hb
      simp only [φ, Prod.mk.injEq] at hab
      have hmod_pm : a ≡ b [MOD p * M] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hab.1, hab.2⟩
      change a % (p * M) = b % (p * M) at hmod_pm
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod_pm
    have himg : (range (p * M)).image φ = range p ×ˢ range M := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_image.mp hx with ⟨a, ha, rfl⟩
        exact hmap a ha
      · rw [card_image_of_injOn hinj, card_product,
          card_range, card_range, card_range]
    have hval : ∀ a ∈ range (p * M),
        ∏ q ∈ insert p T, h q a = h p (φ a).1 * ∏ q ∈ T, h q (φ a).2 := by
      intro a _
      rw [prod_insert hpT]
      congr 1
      · exact hmod p (mem_insert_self p T) a (a % p) (Nat.mod_mod a p).symm
      · refine prod_congr rfl fun q hq => ?_
        have hqM : q ∣ M := dvd_prod_of_mem _ hq
        exact hmod' q hq a (a % M) (Nat.mod_mod_of_dvd a hqM).symm
    calc ∑ a ∈ range (p * M), ∏ q ∈ insert p T, h q a
        = ∑ a ∈ range (p * M), (h p (φ a).1 * ∏ q ∈ T, h q (φ a).2) :=
          sum_congr rfl hval
      _ = ∑ xy ∈ (range (p * M)).image φ, (h p xy.1 * ∏ q ∈ T, h q xy.2) :=
          (sum_image (f := fun xy : ℕ × ℕ => h p xy.1 * ∏ q ∈ T, h q xy.2) hinj).symm
      _ = ∑ xy ∈ range p ×ˢ range M, (h p xy.1 * ∏ q ∈ T, h q xy.2) := by
          rw [himg]
      _ = (∑ x ∈ range p, h p x) * (∑ y ∈ range M, ∏ q ∈ T, h q y) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun x _ => ?_
          exact (mul_sum (range M) (fun y => ∏ q ∈ T, h q y) (h p x)).symm
      _ = (∑ x ∈ range p, h p x) * ∏ q ∈ T, ∑ a ∈ range q, h q a := by
          rw [ih hT' hmod']
private lemma sum_range_xi_pow {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    (∑ a ∈ range p, xi p a ^ e) = if Even e then 2 else 0 := by
  have h0_mem : (0 : ℕ) ∈ range p := mem_range.mpr (by omega)
  have hm1_mem : p - 1 ∈ range p := mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ p - 1 := by omega
  have hsplit : ∑ a ∈ range p, xi p a ^ e = xi p 0 ^ e + xi p (p - 1) ^ e := by
    have hrest : ∀ a ∈ range p, a ∉ ({0, p - 1} : Finset ℕ) → xi p a ^ e = 0 := by
      intro a ha hnot
      rw [mem_range] at ha
      simp only [mem_insert, mem_singleton, not_or] at hnot
      have hnd1 : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) ha
      have hnd2 : ¬ p ∣ a + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp [xi, hnd1, hnd2, zero_pow (by omega : e ≠ 0)]
    have hsub : ({0, p - 1} : Finset ℕ) ⊆ range p := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← sum_subset hsub hrest, sum_pair hne]
  rw [hsplit]
  have hxi0 : xi p 0 = 1 := by
    have hnd : ¬ p ∣ 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp [xi, hnd]
  have hxim1 : xi p (p - 1) = -1 := by
    have hnd : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hd : p ∣ (p - 1) + 1 := by rw [Nat.sub_add_cancel (by omega)]
    simp [xi, hnd, hd]
  rw [hxi0, hxim1, one_pow]
  by_cases hev : Even e
  · rw [if_pos hev, hev.neg_one_pow]; norm_num
  · rw [if_neg hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
private noncomputable def tupleWeight (r : ℕ) (f : Fin r → ℕ) : ℝ :=
  let T := univ.image f
  if ∀ p ∈ T, Even ((univ.filter (fun i => f i = p)).card) then
    ∏ p ∈ T, (2 : ℝ) / (p : ℝ)
  else 0
private noncomputable def momentMain (r : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin r => S), tupleWeight r f
private def Xsum (y n : ℕ) : ℝ :=
  ∑ p ∈ oddSmallPrimes y, xi p n
private lemma Xsum_eq_diff (y n : ℕ) :
    Xsum y n = (omegaSmall y n : ℝ) - (omegaSmall y (n + 1) : ℝ) := by
  unfold Xsum xi omegaSmall
  rw [sum_sub_distrib]
  simp [sum_boole]
private lemma sum_pow_eq_piFinset {S : Finset ℕ} (g : ℕ → ℝ) (r : ℕ) :
    (∑ p ∈ S, g p) ^ r = ∑ f ∈ Fintype.piFinset (fun _ : Fin r => S), ∏ i : Fin r, g (f i) := by
  induction r with
  | zero =>
    have huniv : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [huniv]; simp
  | succ r ih =>
    rw [pow_succ', ih, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
    refine sum_nbij (fun pf => Fin.cons pf.1 pf.2) ?_ ?_ ?_ ?_
    · intro pf hpf
      rw [mem_product, Fintype.mem_piFinset] at hpf
      rw [Fintype.mem_piFinset]
      intro i
      refine Fin.cases hpf.1 (fun j => hpf.2 j) i
    · intro a _ b _ hab
      have h0 : a.1 = b.1 := by simpa using congrFun hab 0
      have htail : a.2 = b.2 := funext fun j => by simpa using congrFun hab j.succ
      exact Prod.ext h0 htail
    · intro f hf
      simp only [mem_coe, Fintype.mem_piFinset] at hf
      refine ⟨(f 0, fun j => f j.succ), ?_, ?_⟩
      · exact mem_coe.mpr (mem_product.mpr ⟨hf 0, Fintype.mem_piFinset.mpr fun j => hf j.succ⟩)
      · funext i
        refine Fin.cases rfl (fun _ => rfl) i
    · intro pf _
      rw [Fin.prod_univ_succ]
      rfl
private lemma moment_approx_main (r y N : ℕ) (hy : 3 ≤ y) (hN : 1 ≤ N) :
    |(∑ n ∈ Icc 1 N, Xsum y n ^ r) / (N : ℝ) - momentMain r (oddSmallPrimes y)| ≤
      2 * (y : ℝ) ^ (2 * r) / (N : ℝ) := by
  let S := oddSmallPrimes y
  let Fset := Fintype.piFinset (fun _ : Fin r => S)
  have hpow : ∀ n : ℕ, Xsum y n ^ r = ∑ f ∈ Fset, ∏ i : Fin r, xi (f i) n := by
    intro n
    exact sum_pow_eq_piFinset (fun p => xi p n) r
  have hsum_eq : (∑ n ∈ Icc 1 N, Xsum y n ^ r) / (N : ℝ) - momentMain r S =
      ∑ f ∈ Fset, ((∑ n ∈ Icc 1 N, ∏ i : Fin r, xi (f i) n) / (N : ℝ) - tupleWeight r f) := by
    simp only [hpow, momentMain]
    rw [sum_comm, sum_div, ← sum_sub_distrib]
  rw [hsum_eq]
  have hterm : ∀ f ∈ Fset,
      |(∑ n ∈ Icc 1 N, ∏ i : Fin r, xi (f i) n) / (N : ℝ) - tupleWeight r f| ≤
        2 * (y : ℝ) ^ r / (N : ℝ) := by
    intro f hf
    have hfS : ∀ i : Fin r, f i ∈ S := Fintype.mem_piFinset.mp hf
    let T := univ.image f
    let e : ℕ → ℕ := fun p => (univ.filter (fun i : Fin r => f i = p)).card
    have hT_sub : T ⊆ S := by
      intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact hfS i
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.mp (hT_sub hp)).2
    have hT_ge3 : ∀ p ∈ T, 3 ≤ p := fun p hp => (mem_Icc.mp (mem_filter.mp (hT_sub hp)).1).1
    have hT_le : ∀ p ∈ T, p ≤ y := fun p hp => (mem_Icc.mp (mem_filter.mp (hT_sub hp)).1).2
    have he_pos : ∀ p ∈ T, 1 ≤ e p := by
      intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
    have hprod_eq : ∀ n : ℕ, ∏ i : Fin r, xi (f i) n = ∏ p ∈ T, xi p n ^ (e p) := by
      intro n
      rw [← prod_fiberwise_of_maps_to (g := f) (fun i _ => mem_image_of_mem f (mem_univ i))]
      refine prod_congr rfl fun p _ => ?_
      rw [← prod_const]
      refine prod_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    let Q := ∏ p ∈ T, p
    have hQ_pos : 0 < Q := prod_pos fun p hp => (hT_prime p hp).pos
    have hQ_le : Q ≤ y ^ r := by
      have hcard : T.card ≤ r := by
        calc T.card ≤ (univ : Finset (Fin r)).card := card_image_le
          _ = r := Fintype.card_fin r
      calc Q = ∏ p ∈ T, p := rfl
        _ ≤ ∏ _p ∈ T, y := prod_le_prod' fun p hp => hT_le p hp
        _ = y ^ T.card := by simp
        _ ≤ y ^ r := Nat.pow_le_pow_right (by omega) hcard
    have hper : ∀ n, (∏ p ∈ T, xi p (n + Q) ^ e p) = ∏ p ∈ T, xi p n ^ e p := by
      intro n
      refine prod_congr rfl fun p hp => ?_
      congr 1
      have hpQ : p ∣ Q := dvd_prod_of_mem _ hp
      rcases hpQ with ⟨c, hc⟩
      exact xi_mod_eq (by rw [hc, Nat.add_mul_mod_self_left])
    have hbdd : ∀ n, |∏ p ∈ T, xi p n ^ e p| ≤ 1 := by
      intro n
      rw [abs_prod]
      refine prod_le_one (fun _ _ => abs_nonneg _) (fun p _ => ?_)
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_xi_le_one p n)
    have havg : (∑ a ∈ range Q, ∏ p ∈ T, xi p a ^ e p) / (Q : ℝ) = tupleWeight r f := by
      have hcrt := sum_range_prod_crt hT_prime (fun p a => xi p a ^ e p)
        (fun p _ a b hab => by rw [xi_mod_eq hab])
      rw [hcrt]
      have hQcast : (Q : ℝ) = ∏ p ∈ T, (p : ℝ) := by simp [Q]
      rw [hQcast, ← prod_div_distrib]
      dsimp only [tupleWeight]
      by_cases hev : ∀ p ∈ T, Even (e p)
      · rw [if_pos hev]
        refine prod_congr rfl fun p hp => ?_
        rw [sum_range_xi_pow (hT_ge3 p hp) (he_pos p hp), if_pos (hev p hp)]
      · rw [if_neg hev]
        push Not at hev
        obtain ⟨p0, hp0T, hodd⟩ := hev
        refine prod_eq_zero hp0T ?_
        rw [sum_range_xi_pow (hT_ge3 p0 hp0T) (he_pos p0 hp0T), if_neg hodd, zero_div]
    simp_rw [hprod_eq]
    rw [← havg]
    calc |(∑ n ∈ Icc 1 N, ∏ p ∈ T, xi p n ^ e p) / (N : ℝ) -
            (∑ a ∈ range Q, ∏ p ∈ T, xi p a ^ e p) / (Q : ℝ)|
        ≤ 2 * (Q : ℝ) / (N : ℝ) := period_avg_approx hQ_pos (by omega) hper hbdd
      _ ≤ 2 * (y : ℝ) ^ r / (N : ℝ) := by
          gcongr
          exact_mod_cast hQ_le
  have hFcard : (Fset.card : ℝ) ≤ (y : ℝ) ^ r := by
    have hScard : S.card ≤ y := by
      calc S.card ≤ (Icc 3 y).card := card_filter_le _ _
        _ ≤ y := by simp
    have hFnat : Fset.card ≤ y ^ r := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left hScard r
    exact_mod_cast hFnat
  calc |∑ f ∈ Fset, ((∑ n ∈ Icc 1 N, ∏ i : Fin r, xi (f i) n) / (N : ℝ) - tupleWeight r f)|
      ≤ ∑ f ∈ Fset, |(∑ n ∈ Icc 1 N, ∏ i : Fin r, xi (f i) n) / (N : ℝ) - tupleWeight r f| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ Fset, (2 * (y : ℝ) ^ r / (N : ℝ)) := sum_le_sum hterm
    _ = (Fset.card : ℝ) * (2 * (y : ℝ) ^ r / (N : ℝ)) := by simp
    _ ≤ (y : ℝ) ^ r * (2 * (y : ℝ) ^ r / (N : ℝ)) := by gcongr
    _ = 2 * (y : ℝ) ^ (2 * r) / (N : ℝ) := by
        rw [show 2 * r = r + r by omega, pow_add]; ring
private lemma momentMain_odd {r : ℕ} (hr : Odd r) (S : Finset ℕ) : momentMain r S = 0 := by
  unfold momentMain
  refine sum_eq_zero fun f _ => ?_
  unfold tupleWeight
  rw [if_neg]
  intro hev
  have hsum : ∑ p ∈ univ.image f, (univ.filter (fun i : Fin r => f i = p)).card = r := by
    have := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin r))
      (univ.image f) f
    simpa [filter_true_of_mem (fun i _ => mem_image_of_mem f (mem_univ i))] using this
  have heven_r : Even r := by
    rw [← hsum]
    exact even_sum _ hev
  exact (Nat.not_even_iff_odd.mpr hr) heven_r
private lemma sum_powersetCard_prod_le {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) :
    ∀ s : ℕ, ∑ A ∈ S.powersetCard s, ∏ p ∈ A, w p ≤ (∑ p ∈ S, w p) ^ s := by
  intro s
  induction s generalizing S with
  | zero => simp
  | succ s ih =>
    have hsum_eq : ((s + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (s + 1), ∏ p ∈ A, w p =
        ∑ p ∈ S, w p * ∑ B ∈ (S.erase p).powersetCard s, ∏ q ∈ B, w q := by
      have h1 : ((s + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (s + 1), ∏ p ∈ A, w p =
          ∑ A ∈ S.powersetCard (s + 1), ∑ p ∈ A, ∏ q ∈ A, w q := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        rw [sum_const, (mem_powersetCard.mp hA).2, nsmul_eq_mul]
      rw [h1]
      have h2 : ∑ A ∈ S.powersetCard (s + 1), ∑ p ∈ A, ∏ q ∈ A, w q =
          ∑ p ∈ S, ∑ A ∈ (S.powersetCard (s + 1)).filter (fun A => p ∈ A), ∏ q ∈ A, w q := by
        have hsub : ∀ A ∈ S.powersetCard (s + 1),
            ∑ p ∈ A, ∏ q ∈ A, w q = ∑ p ∈ S, if p ∈ A then ∏ q ∈ A, w q else 0 := by
          intro A hA
          rw [← sum_filter, filter_mem_eq_inter,
            inter_eq_right.mpr (mem_powersetCard.mp hA).1]
        rw [sum_congr rfl hsub, sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_filter]
      rw [h2]
      refine sum_congr rfl fun p hp => ?_
      rw [mul_sum]
      refine sum_nbij (fun A => A.erase p) ?_ ?_ ?_ ?_
      · intro A hA
        rw [mem_filter, mem_powersetCard] at hA
        refine mem_powersetCard.mpr ⟨erase_subset_erase p hA.1.1, ?_⟩
        rw [card_erase_of_mem hA.2, hA.1.2]; omega
      · intro A1 hA1 A2 hA2 heq
        simp only [mem_coe, mem_filter] at hA1 hA2
        dsimp only at heq
        rw [← insert_erase hA1.2, ← insert_erase hA2.2, heq]
      · intro B hB
        simp only [mem_coe, mem_powersetCard] at hB
        have hpB : p ∉ B := fun h => (mem_erase.mp (hB.1 h)).1 rfl
        refine ⟨insert p B, ?_, erase_insert hpB⟩
        exact mem_coe.mpr (mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨insert_subset hp (hB.1.trans (erase_subset p S)),
            by rw [card_insert_of_notMem hpB, hB.2]⟩, mem_insert_self p B⟩)
      · intro A hA
        rw [mem_filter] at hA
        exact (mul_prod_erase A w hA.2).symm
    have hle : ∑ p ∈ S, w p * ∑ B ∈ (S.erase p).powersetCard s, ∏ q ∈ B, w q ≤
        (∑ p ∈ S, w p) ^ (s + 1) := by
      rw [pow_succ', sum_mul]
      refine sum_le_sum fun p hp => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hw p hp)
      have hw' : ∀ q ∈ S.erase p, 0 ≤ w q := fun q hq => hw q (mem_of_mem_erase hq)
      calc ∑ B ∈ (S.erase p).powersetCard s, ∏ q ∈ B, w q
          ≤ (∑ q ∈ S.erase p, w q) ^ s := ih hw'
        _ ≤ (∑ q ∈ S, w q) ^ s :=
            pow_le_pow_left₀ (sum_nonneg hw')
              (sum_le_sum_of_subset_of_nonneg (erase_subset p S)
                (fun q hq _ => hw q hq)) s
    have hs_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
    have hnonneg : 0 ≤ ∑ A ∈ S.powersetCard (s + 1), ∏ p ∈ A, w p :=
      sum_nonneg fun A hA => prod_nonneg fun p hp =>
        hw p ((mem_powersetCard.mp hA).1 hp)
    nlinarith
private noncomputable def pairMaps (k : ℕ) (S : Finset ℕ) : Finset (Fin (2 * k) → ℕ) :=
  open Classical in
  (Fintype.piFinset (fun _ : Fin (2 * k) => S)).filter fun f =>
    ∀ p ∈ univ.image f, (univ.filter (fun i => f i = p)).card = 2
private lemma mem_pairMaps_iff {k : ℕ} {S : Finset ℕ} {f : Fin (2 * k) → ℕ} :
    f ∈ pairMaps k S ↔
      (∀ i, f i ∈ S) ∧ ∀ p ∈ univ.image f, (univ.filter (fun i => f i = p)).card = 2 := by
  open Classical in
  simp only [pairMaps, mem_filter, Fintype.mem_piFinset]
private lemma pairMaps_subset (k : ℕ) (S : Finset ℕ) :
    pairMaps k S ⊆ Fintype.piFinset (fun _ : Fin (2 * k) => S) := by
  intro f hf
  exact Fintype.mem_piFinset.mpr (mem_pairMaps_iff.mp hf).1
private noncomputable def pairSum (k : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ f ∈ pairMaps k S, ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ)
private lemma pairSum_zero (S : Finset ℕ) : pairSum 0 S = 1 := by
  unfold pairSum
  have hpm : pairMaps 0 S = {Fin.elim0} := by
    ext f
    rw [mem_pairMaps_iff, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _
      refine ⟨fun i => i.elim0, fun p hp => ?_⟩
      rcases mem_image.mp hp with ⟨i, _, _⟩
      exact i.elim0
  rw [hpm]; simp
private lemma pairSum_mono {k : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) :
    pairSum k S ≤ pairSum k T := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
  intro f hf
  rw [mem_pairMaps_iff] at hf ⊢
  exact ⟨fun i => hST (hf.1 i), hf.2⟩
private lemma pairSum_nonneg (k : ℕ) (S : Finset ℕ) : 0 ≤ pairSum k S :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hsplit : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
      ext x; simp only [mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (t a) (s.biUnion t \ t a) := disjoint_sdiff
    rw [hsplit, sum_union hdisj]
    have hle : ∑ b ∈ s.biUnion t \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun b _ _ => hf b)
    linarith
/-- Given `i < j : Fin (2 * k + 2)` and `p ∈ S`, the fiber `{f ∈ pairMaps (k + 1) S : f i = p ∧ f j = p}`
has weight sum equal to `(2 / p) * pairSum k (S.erase p)`. -/
private lemma pairSum_fixed_pair_eq (k : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p ∈ S)
    {i j : Fin (2 * (k + 1))} (hij : i < j) :
    ∑ f ∈ (pairMaps (k + 1) S).filter (fun f => f i = p ∧ f j = p),
      ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) =
      ((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p) := by
  have hj_ne : i ≠ j := ne_of_lt hij
  obtain ⟨i', hi'_spec⟩ := Fin.exists_succAbove_eq hj_ne
  let skip : Fin (2 * k) → Fin (2 * (k + 1)) := fun t => j.succAbove (i'.succAbove t)
  have hskip_inj : Function.Injective skip :=
    Fin.succAbove_right_injective.comp Fin.succAbove_right_injective
  have hskip_ne_j : ∀ t, skip t ≠ j := fun t => Fin.succAbove_ne j _
  have hskip_ne_i : ∀ t, skip t ≠ i := fun t h => by
    rw [← hi'_spec] at h
    exact Fin.succAbove_ne i' t (Fin.succAbove_right_injective h)
  have hskip_surj : ∀ u : Fin (2 * (k + 1)), u ≠ i → u ≠ j → ∃ t : Fin (2 * k), skip t = u := by
    intro u hui huj
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq huj
    have hvi : v ≠ i' := fun h => hui (by rw [h, hi'_spec])
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hvi
    exact ⟨t, rfl⟩
  let restrict : (Fin (2 * (k + 1)) → ℕ) → (Fin (2 * k) → ℕ) := fun f t => f (skip t)
  let extend : (Fin (2 * k) → ℕ) → (Fin (2 * (k + 1)) → ℕ) := fun g u =>
    if h : u = i ∨ u = j then p
    else g (Classical.choose (hskip_surj u (not_or.mp h).1 (not_or.mp h).2))
  have hext_i : ∀ g, extend g i = p := fun g => by simp [extend]
  have hext_j : ∀ g, extend g j = p := fun g => by simp [extend]
  have hext_skip : ∀ g t, extend g (skip t) = g t := by
    intro g t
    have hnot : ¬ (skip t = i ∨ skip t = j) := not_or.mpr ⟨hskip_ne_i t, hskip_ne_j t⟩
    simp only [extend, dif_neg hnot]
    congr 1
    exact hskip_inj (Classical.choose_spec (hskip_surj (skip t) (hskip_ne_i t) (hskip_ne_j t)))
  have hrestrict_ext : ∀ g, restrict (extend g) = g := by
    intro g; funext t; exact hext_skip g t
  have hext_restrict : ∀ f, f i = p → f j = p → extend (restrict f) = f := by
    intro f hfi hfj
    funext u
    by_cases hu : u = i ∨ u = j
    · simp only [extend, dif_pos hu]
      rcases hu with rfl | rfl <;> simp [hfi, hfj]
    · simp only [extend, dif_neg hu, restrict]
      rw [Classical.choose_spec (hskip_surj u (not_or.mp hu).1 (not_or.mp hu).2)]
  have hfiber_eq : ∀ f : Fin (2 * (k + 1)) → ℕ, f i = p → f j = p →
      ∀ q ≠ p, univ.filter (fun u => f u = q) =
        (univ.filter (fun t => restrict f t = q)).image skip := by
    intro f hfi hfj q hqp
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, restrict]
    constructor
    · intro hfu
      have hui : u ≠ i := fun h => hqp (by rw [← hfu, h, hfi])
      have huj : u ≠ j := fun h => hqp (by rw [← hfu, h, hfj])
      obtain ⟨t, rfl⟩ := hskip_surj u hui huj
      exact ⟨t, hfu, rfl⟩
    · rintro ⟨t, hft, rfl⟩
      exact hft
  have hcard_fiber : ∀ f : Fin (2 * (k + 1)) → ℕ, f i = p → f j = p →
      ∀ q ≠ p, (univ.filter (fun u => f u = q)).card =
        (univ.filter (fun t => restrict f t = q)).card := by
    intro f hfi hfj q hqp
    rw [hfiber_eq f hfi hfj q hqp, card_image_of_injective _ hskip_inj]
  have himg_eq : ∀ f : Fin (2 * (k + 1)) → ℕ, f i = p → f j = p →
      univ.image f = insert p (univ.image (restrict f)) := by
    intro f hfi hfj
    ext q
    simp only [mem_image, mem_univ, true_and, mem_insert, restrict]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : u = i ∨ u = j
      · left; rcases hu with rfl | rfl <;> simp [hfi, hfj]
      · right
        obtain ⟨t, rfl⟩ := hskip_surj u (not_or.mp hu).1 (not_or.mp hu).2
        exact ⟨t, rfl⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · exact ⟨i, hfi⟩
      · exact ⟨skip t, rfl⟩
  unfold pairSum
  rw [mul_sum]
  refine sum_nbij restrict ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_filter, mem_pairMaps_iff] at hf
    rcases hf with ⟨⟨hfS, hfib⟩, hfi, hfj⟩
    have hp_img : p ∈ univ.image f := mem_image.mpr ⟨i, mem_univ i, hfi⟩
    have hp_card : (univ.filter (fun u => f u = p)).card = 2 := hfib p hp_img
    have hpair_eq : univ.filter (fun u => f u = p) = {i, j} := by
      symm
      apply eq_of_subset_of_card_le
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rw [mem_filter]
        exact ⟨mem_univ u, by rcases hu with rfl | rfl <;> assumption⟩
      · rw [hp_card, card_pair hj_ne]
    have hnotp : ∀ t, restrict f t ≠ p := by
      intro t ht
      have hmem : skip t ∈ univ.filter (fun u => f u = p) :=
        mem_filter.mpr ⟨mem_univ _, ht⟩
      rw [hpair_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact hskip_ne_i t h
      · exact hskip_ne_j t h
    rw [mem_pairMaps_iff]
    refine ⟨fun t => mem_erase.mpr ⟨hnotp t, hfS (skip t)⟩, ?_⟩
    intro q hq
    rcases mem_image.mp hq with ⟨t, _, rfl⟩
    have hqp : restrict f t ≠ p := hnotp t
    rw [← hcard_fiber f hfi hfj _ hqp]
    exact hfib _ (mem_image.mpr ⟨skip t, mem_univ _, rfl⟩)
  · intro f1 hf1 f2 hf2 heq
    simp only [mem_coe, mem_filter] at hf1 hf2
    rw [← hext_restrict f1 hf1.2.1 hf1.2.2, ← hext_restrict f2 hf2.2.1 hf2.2.2, heq]
  · intro g hg
    simp only [mem_coe, mem_pairMaps_iff] at hg
    refine ⟨extend g, ?_, hrestrict_ext g⟩
    rw [mem_coe, mem_filter, mem_pairMaps_iff]
    refine ⟨⟨?_, ?_⟩, hext_i g, hext_j g⟩
    · intro u
      by_cases hu : u = i ∨ u = j
      · simp only [extend, dif_pos hu]; exact hp
      · obtain ⟨t, rfl⟩ := hskip_surj u (not_or.mp hu).1 (not_or.mp hu).2
        rw [hext_skip]
        exact mem_of_mem_erase (hg.1 t)
    · intro q hq
      rw [himg_eq (extend g) (hext_i g) (hext_j g), hrestrict_ext g, mem_insert] at hq
      rcases hq with hqp | hq
      · rw [hqp]
        have hfilt : univ.filter (fun u => extend g u = p) = {i, j} := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_insert,
            mem_singleton]
          constructor
          · intro hu
            by_contra hnot
            obtain ⟨t, rfl⟩ := hskip_surj u (not_or.mp hnot).1 (not_or.mp hnot).2
            rw [hext_skip] at hu
            exact (mem_erase.mp (hg.1 t)).1 hu
          · rintro (rfl | rfl)
            · exact hext_i g
            · exact hext_j g
        rw [hfilt, card_pair hj_ne]
      · rcases mem_image.mp hq with ⟨t, _, rfl⟩
        have hqp : g t ≠ p := (mem_erase.mp (hg.1 t)).1
        rw [hcard_fiber (extend g) (hext_i g) (hext_j g) (g t) hqp, hrestrict_ext g]
        exact hg.2 (g t) hq
  · intro f hf
    rw [mem_filter, mem_pairMaps_iff] at hf
    rcases hf with ⟨⟨_, hfib⟩, hfi, hfj⟩
    have hp_card : (univ.filter (fun u => f u = p)).card = 2 :=
      hfib p (mem_image.mpr ⟨i, mem_univ i, hfi⟩)
    have hpair_eq : univ.filter (fun u => f u = p) = {i, j} := by
      symm
      apply eq_of_subset_of_card_le
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        exact mem_filter.mpr ⟨mem_univ u, by rcases hu with rfl | rfl <;> assumption⟩
      · rw [hp_card, card_pair hj_ne]
    have hp_not_img : p ∉ univ.image (restrict f) := by
      intro hmem
      rcases mem_image.mp hmem with ⟨t, _, ht⟩
      have : skip t ∈ univ.filter (fun u => f u = p) :=
        mem_filter.mpr ⟨mem_univ _, ht⟩
      rw [hpair_eq, mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact hskip_ne_i t h
      · exact hskip_ne_j t h
    rw [himg_eq f hfi hfj, prod_insert hp_not_img]
private lemma pairSum_succ (k : ℕ) (S : Finset ℕ) :
    pairSum (k + 1) S =
      (2 * k + 1 : ℝ) * ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p) := by
  let idxSet : Finset (ℕ × Fin (2 * (k + 1))) :=
    S ×ˢ (univ.filter (fun j : Fin (2 * (k + 1)) => (0 : Fin (2 * (k + 1))) < j))
  have hpart : pairSum (k + 1) S =
      ∑ pj ∈ idxSet,
        ∑ f ∈ (pairMaps (k + 1) S).filter (fun f => f 0 = pj.1 ∧ f pj.2 = pj.1),
          ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) := by
    unfold pairSum
    have huniq : ∀ f ∈ pairMaps (k + 1) S,
        ∃! pj ∈ idxSet, f 0 = pj.1 ∧ f pj.2 = pj.1 := by
      intro f hf
      rw [mem_pairMaps_iff] at hf
      have h0S : f 0 ∈ S := hf.1 0
      have hcard : (univ.filter (fun u => f u = f 0)).card = 2 :=
        hf.2 (f 0) (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
      have hcard_pos : (univ.filter (fun u => f u = f 0 ∧ u ≠ 0)).card = 1 := by
        have hsub : univ.filter (fun u => f u = f 0 ∧ u ≠ 0) =
            (univ.filter (fun u => f u = f 0)).erase 0 := by
          ext u; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
        have h0mem : (0 : Fin (2 * (k + 1))) ∈ univ.filter (fun u => f u = f 0) :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        rw [hsub, card_erase_of_mem h0mem, hcard]
      obtain ⟨j, hj⟩ := card_eq_one.mp hcard_pos
      have hj_mem : j ∈ univ.filter (fun u => f u = f 0 ∧ u ≠ 0) := by
        rw [hj]; exact mem_singleton_self j
      rw [mem_filter] at hj_mem
      have hj0 : (0 : Fin (2 * (k + 1))) < j := Fin.pos_iff_ne_zero.mpr hj_mem.2.2
      refine ⟨(f 0, j), ⟨mem_product.mpr ⟨h0S, mem_filter.mpr ⟨mem_univ _, hj0⟩⟩,
        rfl, hj_mem.2.1⟩, ?_⟩
      rintro ⟨p', j'⟩ ⟨hpj', hp', hj'⟩
      rw [mem_product, mem_filter] at hpj'
      subst hp'
      have hj'_mem : j' ∈ univ.filter (fun u => f u = f 0 ∧ u ≠ 0) :=
        mem_filter.mpr ⟨mem_univ _, hj', ne_of_gt hpj'.2.2⟩
      rw [hj, mem_singleton] at hj'_mem
      rw [hj'_mem]
    have hsum_ite : ∀ f ∈ pairMaps (k + 1) S,
        ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) =
        ∑ pj ∈ idxSet, if f 0 = pj.1 ∧ f pj.2 = pj.1 then
          ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) else 0 := by
      intro f hf
      obtain ⟨pj, ⟨hpj, hcond⟩, huniq'⟩ := huniq f hf
      rw [sum_eq_single pj]
      · rw [if_pos hcond]
      · intro b hb hne
        rw [if_neg]
        intro hbc
        exact hne (huniq' b ⟨hb, hbc⟩)
      · intro hnot; exact absurd hpj hnot
    calc ∑ f ∈ pairMaps (k + 1) S, ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ)
        = ∑ f ∈ pairMaps (k + 1) S, ∑ pj ∈ idxSet,
            if f 0 = pj.1 ∧ f pj.2 = pj.1 then
              ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) else 0 :=
          sum_congr rfl hsum_ite
      _ = ∑ pj ∈ idxSet, ∑ f ∈ pairMaps (k + 1) S,
            if f 0 = pj.1 ∧ f pj.2 = pj.1 then
              ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) else 0 := sum_comm
      _ = ∑ pj ∈ idxSet,
            ∑ f ∈ (pairMaps (k + 1) S).filter (fun f => f 0 = pj.1 ∧ f pj.2 = pj.1),
              ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) := by
          refine sum_congr rfl fun pj _ => ?_
          rw [sum_filter]
  rw [hpart]
  have heval : ∑ pj ∈ idxSet,
      ∑ f ∈ (pairMaps (k + 1) S).filter (fun f => f 0 = pj.1 ∧ f pj.2 = pj.1),
        ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) =
      ∑ pj ∈ idxSet, ((2 : ℝ) / (pj.1 : ℝ)) * pairSum k (S.erase pj.1) := by
    refine sum_congr rfl fun pj hpj => ?_
    rw [mem_product, mem_filter] at hpj
    exact pairSum_fixed_pair_eq k S hpj.1 hpj.2.2
  rw [heval, sum_product]
  have hcard_j : (univ.filter (fun j : Fin (2 * (k + 1)) => (0 : Fin (2 * (k + 1))) < j)).card =
      2 * k + 1 := by
    have hcomp : univ.filter (fun j : Fin (2 * (k + 1)) => (0 : Fin (2 * (k + 1))) < j) =
        univ.erase (0 : Fin (2 * (k + 1))) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact Fin.pos_iff_ne_zero
    rw [hcomp, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  simp only [sum_const, hcard_j, nsmul_eq_mul]
  rw [← mul_sum]
  push_cast
  ring
private lemma pairSum_sub_erase_le (k : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    pairSum (k + 1) S - pairSum (k + 1) (S.erase p) ≤
      (2 * k + 2 : ℝ) ^ 2 * ((2 : ℝ) / (p : ℝ)) * pairSum k S := by
  have hsub : pairMaps (k + 1) (S.erase p) ⊆ pairMaps (k + 1) S := by
    intro f hf
    rw [mem_pairMaps_iff] at hf ⊢
    exact ⟨fun i => mem_of_mem_erase (hf.1 i), hf.2⟩
  have hdiff_eq : pairSum (k + 1) S - pairSum (k + 1) (S.erase p) =
      ∑ f ∈ pairMaps (k + 1) S \ pairMaps (k + 1) (S.erase p),
        ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ) := by
    unfold pairSum
    rw [← sum_sdiff hsub]
    ring
  rw [hdiff_eq]
  let pairs : Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1))) :=
    (univ ×ˢ univ).filter fun ij => ij.1 < ij.2
  let w : (Fin (2 * (k + 1)) → ℕ) → ℝ := fun f => ∏ q ∈ univ.image f, (2 : ℝ) / (q : ℝ)
  have hw_nn : ∀ f, 0 ≤ w f := fun _ => prod_nonneg fun _ _ => by positivity
  have hex_pair : ∀ f ∈ pairMaps (k + 1) S \ pairMaps (k + 1) (S.erase p),
      ∃ ij ∈ pairs, f ij.1 = p ∧ f ij.2 = p := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    have hp_hit : ∃ u : Fin (2 * (k + 1)), f u = p := by
      by_contra hno
      push Not at hno
      apply hf.2
      rw [mem_pairMaps_iff] at hf ⊢
      exact ⟨fun u => mem_erase.mpr ⟨hno u, hf.1.1 u⟩, hf.1.2⟩
    obtain ⟨u0, hu0⟩ := hp_hit
    have hcard : (univ.filter (fun u => f u = p)).card = 2 :=
      (mem_pairMaps_iff.mp hf.1).2 p (mem_image.mpr ⟨u0, mem_univ _, hu0⟩)
    obtain ⟨a, b, hab, hset⟩ := card_eq_two.mp hcard
    have ha : f a = p :=
      (mem_filter.mp (show a ∈ univ.filter (fun u => f u = p) by rw [hset]; simp)).2
    have hb : f b = p :=
      (mem_filter.mp (show b ∈ univ.filter (fun u => f u = p) by rw [hset]; simp)).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt⟩,
        ha, hb⟩
    · exact ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt⟩,
        hb, ha⟩
  calc ∑ f ∈ pairMaps (k + 1) S \ pairMaps (k + 1) (S.erase p), w f
      ≤ ∑ f ∈ pairMaps (k + 1) S \ pairMaps (k + 1) (S.erase p),
          ∑ ij ∈ pairs, if f ij.1 = p ∧ f ij.2 = p then w f else 0 := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨ij, hij, hcond⟩ := hex_pair f hf
        calc w f = (if f ij.1 = p ∧ f ij.2 = p then w f else 0) := (if_pos hcond).symm
          _ ≤ ∑ ij' ∈ pairs, if f ij'.1 = p ∧ f ij'.2 = p then w f else 0 :=
              single_le_sum (f := fun ij' => if f ij'.1 = p ∧ f ij'.2 = p then w f else 0)
                (fun _ _ => by split_ifs <;> [exact hw_nn f; exact le_rfl]) hij
    _ = ∑ ij ∈ pairs, ∑ f ∈ pairMaps (k + 1) S \ pairMaps (k + 1) (S.erase p),
          if f ij.1 = p ∧ f ij.2 = p then w f else 0 := sum_comm
    _ ≤ ∑ ij ∈ pairs, ∑ f ∈ pairMaps (k + 1) S,
          if f ij.1 = p ∧ f ij.2 = p then w f else 0 := by
        refine sum_le_sum fun ij _ =>
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun f _ _ => by
            split_ifs <;> [exact hw_nn f; exact le_rfl]
    _ = ∑ ij ∈ pairs,
          ∑ f ∈ (pairMaps (k + 1) S).filter (fun f => f ij.1 = p ∧ f ij.2 = p), w f := by
        refine sum_congr rfl fun ij _ => (sum_filter _ _).symm
    _ = ∑ ij ∈ pairs, ((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p) := by
        refine sum_congr rfl fun ij hij => ?_
        exact pairSum_fixed_pair_eq k S hp (mem_filter.mp hij).2
    _ = (pairs.card : ℝ) * (((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p)) := by simp
    _ ≤ (2 * k + 2 : ℝ) ^ 2 * (((2 : ℝ) / (p : ℝ)) * pairSum k S) := by
        have hpc : (pairs.card : ℝ) ≤ (2 * k + 2 : ℝ) ^ 2 := by
          have hnat : pairs.card ≤ (2 * (k + 1)) ^ 2 := by
            calc pairs.card ≤ (univ ×ˢ univ :
                    Finset (Fin (2 * (k + 1)) × Fin (2 * (k + 1)))).card := card_filter_le _ _
              _ = (2 * (k + 1)) ^ 2 := by
                  rw [card_product, card_univ, Fintype.card_fin, sq]
          have hcast : (pairs.card : ℝ) ≤ (((2 * (k + 1)) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          have hrew : (((2 * (k + 1)) ^ 2 : ℕ) : ℝ) = (2 * k + 2 : ℝ) ^ 2 := by push_cast; ring
          linarith
        have hmono : pairSum k (S.erase p) ≤ pairSum k S := pairSum_mono (erase_subset p S)
        have hp_nn : (0 : ℝ) ≤ (2 : ℝ) / (p : ℝ) := by positivity
        have hps_nn : 0 ≤ pairSum k (S.erase p) := pairSum_nonneg k (S.erase p)
        have h1 : (pairs.card : ℝ) * (((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p)) ≤
            (2 * k + 2 : ℝ) ^ 2 * (((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p)) :=
          mul_le_mul_of_nonneg_right hpc (mul_nonneg hp_nn hps_nn)
        have h2 : (2 * k + 2 : ℝ) ^ 2 * (((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p)) ≤
            (2 * k + 2 : ℝ) ^ 2 * (((2 : ℝ) / (p : ℝ)) * pairSum k S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hp_nn) (by positivity)
        exact h1.trans h2
    _ = (2 * k + 2 : ℝ) ^ 2 * ((2 : ℝ) / (p : ℝ)) * pairSum k S := by ring
private lemma pairSum_le (k : ℕ) (S : Finset ℕ) :
    pairSum k S ≤ gaussMoment (2 * k) * (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) ^ k := by
  induction k with
  | zero => simp [pairSum_zero, gaussMoment]
  | succ k ih =>
    rw [pairSum_succ]
    have hgm : gaussMoment (2 * (k + 1)) = (2 * k + 1 : ℝ) * gaussMoment (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this]; simp [gaussMoment]
    rw [hgm, pow_succ']
    have hsum : ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p) ≤
        (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) * pairSum k S := by
      rw [sum_mul]
      refine sum_le_sum fun p _ => ?_
      exact mul_le_mul_of_nonneg_left (pairSum_mono (erase_subset p S)) (by positivity)
    have hnn : 0 ≤ ∑ p ∈ S, (2 : ℝ) / (p : ℝ) := sum_nonneg fun _ _ => by positivity
    calc (2 * k + 1 : ℝ) * ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * pairSum k (S.erase p)
        ≤ (2 * k + 1 : ℝ) * ((∑ p ∈ S, (2 : ℝ) / (p : ℝ)) * pairSum k S) := by gcongr
      _ ≤ (2 * k + 1 : ℝ) * ((∑ p ∈ S, (2 : ℝ) / (p : ℝ)) *
            (gaussMoment (2 * k) * (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) ^ k)) := by gcongr
      _ = (2 * k + 1 : ℝ) * gaussMoment (2 * k) *
            ((∑ p ∈ S, (2 : ℝ) / (p : ℝ)) * (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) ^ k) := by ring
private lemma sum_inv_sq_set_le (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
  by_cases hne : S.Nonempty
  · let M := S.sup id
    have hM1 : 1 ≤ M := by
      obtain ⟨p, hp⟩ := hne
      exact (hS p hp).trans (le_sup (f := id) hp)
    have hsub : S ⊆ Icc 1 M := fun p hp =>
      mem_Icc.mpr ⟨hS p hp, le_sup (f := id) hp⟩
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ Icc 1 M, (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 - 1 / (M : ℝ) := sum_inv_sq_le_two_sub hM1
      _ ≤ 2 := by
          have h0 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp
private lemma pairSum_lower (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p) →
      1 ≤ ∑ p ∈ S, (2 : ℝ) / (p : ℝ) →
      gaussMoment (2 * k) * (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) ^ k -
        C * (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) ^ (k - 1) ≤ pairSum k S := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun S _ _ => ?_⟩
    simp [pairSum_zero, gaussMoment]
  | succ k ih =>
    obtain ⟨Ck, hCk_nn, hCk⟩ := ih
    cases k with
    | zero =>
      refine ⟨0, le_rfl, fun S _ _ => ?_⟩
      rw [pairSum_succ]
      simp [pairSum_zero, gaussMoment]
    | succ m =>
      let C' : ℝ := (2 * (m + 1) + 1 : ℝ) * (Ck + 8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m))
      have hC'_nn : 0 ≤ C' :=
        mul_nonneg (by positivity)
          (add_nonneg hCk_nn (mul_nonneg (by positivity) (gaussMoment_nonneg (2 * m))))
      refine ⟨C', hC'_nn, fun S hS hW1 => ?_⟩
      set W := ∑ p ∈ S, (2 : ℝ) / (p : ℝ)
      have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
      have hgm : gaussMoment (2 * (m + 2)) = (2 * (m + 1) + 1 : ℝ) * gaussMoment (2 * (m + 1)) := by
        have : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
        rw [this]; simp [gaussMoment]
      rw [pairSum_succ]
      have hdiff_sum :
          W * pairSum (m + 1) S - ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * pairSum (m + 1) (S.erase p) ≤
            8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) * W ^ m := by
        have hrew : W * pairSum (m + 1) S -
            ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * pairSum (m + 1) (S.erase p) =
            ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * (pairSum (m + 1) S - pairSum (m + 1) (S.erase p)) := by
          rw [sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun p _ => by ring
        rw [hrew]
        calc ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * (pairSum (m + 1) S - pairSum (m + 1) (S.erase p))
            ≤ ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) *
                ((2 * m + 2 : ℝ) ^ 2 * ((2 : ℝ) / (p : ℝ)) * pairSum m S) := by
              refine sum_le_sum fun p hp => ?_
              exact mul_le_mul_of_nonneg_left (pairSum_sub_erase_le m S hp) (by positivity)
          _ = 4 * (2 * m + 2 : ℝ) ^ 2 * pairSum m S * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [mul_sum]
              refine sum_congr rfl fun p _ => by ring
          _ ≤ 4 * (2 * m + 2 : ℝ) ^ 2 * pairSum m S * 2 := by
              have hnn : 0 ≤ 4 * (2 * m + 2 : ℝ) ^ 2 * pairSum m S :=
                mul_nonneg (by positivity) (pairSum_nonneg m S)
              exact mul_le_mul_of_nonneg_left (sum_inv_sq_set_le S hS) hnn
          _ ≤ 4 * (2 * m + 2 : ℝ) ^ 2 * (gaussMoment (2 * m) * W ^ m) * 2 := by
              have := pairSum_le m S
              have h1 : 0 ≤ (4 : ℝ) * (2 * m + 2 : ℝ) ^ 2 := by positivity
              nlinarith
          _ = 8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) * W ^ m := by ring
      have hW_pow : W ^ m ≤ W ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg hW_pos.le m]
      have hih := hCk S hS hW1
      have hmain : (2 * (m + 1) + 1 : ℝ) *
          (W * (gaussMoment (2 * (m + 1)) * W ^ (m + 1) - Ck * W ^ m) -
            8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) * W ^ (m + 1)) ≤
          (2 * (m + 1) + 1 : ℝ) * ∑ p ∈ S, ((2 : ℝ) / (p : ℝ)) * pairSum (m + 1) (S.erase p) := by
        have hpos : (0 : ℝ) ≤ 2 * (m + 1) + 1 := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hpos
        have h1 : W * (gaussMoment (2 * (m + 1)) * W ^ (m + 1) - Ck * W ^ m) ≤
            W * pairSum (m + 1) S := mul_le_mul_of_nonneg_left hih hW_pos.le
        have h2 : 8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) * W ^ m ≤
            8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) * W ^ (m + 1) := by
          have : 0 ≤ 8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) :=
            mul_nonneg (by positivity) (gaussMoment_nonneg (2 * m))
          exact mul_le_mul_of_nonneg_left hW_pow this
        linarith
      have hrew_lhs : gaussMoment (2 * (m + 2)) * W ^ (m + 2) - C' * W ^ (m + 1) =
          (2 * (m + 1) + 1 : ℝ) *
            (W * (gaussMoment (2 * (m + 1)) * W ^ (m + 1) - Ck * W ^ m) -
              8 * (2 * m + 2 : ℝ) ^ 2 * gaussMoment (2 * m) * W ^ (m + 1)) := by
        rw [hgm]
        simp only [C']
        ring
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hrew_lhs] using hmain
private lemma momentMain_even_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p) →
      1 ≤ ∑ p ∈ S, (2 : ℝ) / (p : ℝ) →
      |momentMain (2 * k) S / (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) ^ k - gaussMoment (2 * k)| ≤
        C / (∑ p ∈ S, (2 : ℝ) / (p : ℝ)) := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := pairSum_lower k
  let Clow : ℝ := ∑ s ∈ range k, ((s : ℝ) ^ (2 * k))
  refine ⟨max Cp Clow, le_max_of_le_left hCp_nn, fun S hS hW1 => ?_⟩
  set W := ∑ p ∈ S, (2 : ℝ) / (p : ℝ)
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  have hW_pow_pos : 0 < W ^ k := pow_pos hW_pos k
  have hpair_sub : pairMaps k S ⊆ Fintype.piFinset (fun _ : Fin (2 * k) => S) :=
    pairMaps_subset k S
  have hpair_eq : ∑ f ∈ pairMaps k S, tupleWeight (2 * k) f = pairSum k S := by
    refine sum_congr rfl fun f hf => ?_
    have hf' := (mem_pairMaps_iff.mp hf).2
    dsimp only [tupleWeight]
    rw [if_pos]
    intro p hp
    rw [hf' p hp]
    exact ⟨1, rfl⟩
  have hrest_nonneg : 0 ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * k) => S) \ pairMaps k S,
      tupleWeight (2 * k) f := by
    refine sum_nonneg fun f _ => ?_
    dsimp only [tupleWeight]
    split_ifs
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl
  have hrest_le : ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * k) => S) \ pairMaps k S,
      tupleWeight (2 * k) f ≤ Clow * W ^ (k - 1) := by
    classical
    let Rest := (Fintype.piFinset (fun _ : Fin (2 * k) => S) \ pairMaps k S).filter
      (fun f => ∀ p ∈ univ.image f, Even ((univ.filter (fun i => f i = p)).card))
    have hEqRest : ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * k) => S) \ pairMaps k S,
        tupleWeight (2 * k) f =
        ∑ f ∈ Rest, ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun f _ => ?_
      dsimp only [tupleWeight]
      split_ifs <;> rfl
    rw [hEqRest]
    have hcard_lt : ∀ f ∈ Rest, (univ.image f).card < k := by
      intro f hf
      simp only [Rest, mem_filter, Finset.mem_sdiff] at hf
      have hge2 : ∀ p ∈ univ.image f, 2 ≤ (univ.filter (fun i => f i = p)).card := by
        intro p hp
        have hpos : 1 ≤ (univ.filter (fun i => f i = p)).card := by
          rcases mem_image.mp hp with ⟨i, _, rfl⟩
          exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        rcases hf.2 p hp with ⟨m, hm⟩
        omega
      have hsum : ∑ p ∈ univ.image f, (univ.filter (fun i => f i = p)).card = 2 * k := by
        have := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin (2 * k)))
          (univ.image f) f
        simpa [filter_true_of_mem (fun i _ => mem_image_of_mem f (mem_univ i))] using this
      have hnotall2 : ∃ p ∈ univ.image f, (univ.filter (fun i => f i = p)).card ≠ 2 := by
        by_contra hall
        push Not at hall
        exact hf.1.2 (mem_pairMaps_iff.mpr ⟨Fintype.mem_piFinset.mp hf.1.1, hall⟩)
      obtain ⟨p0, hp0, hne2⟩ := hnotall2
      have hp0_gt : 2 < (univ.filter (fun i => f i = p0)).card := by
        have := hge2 p0 hp0; omega
      have hstrict : 2 * (univ.image f).card < 2 * k := by
        calc 2 * (univ.image f).card = ∑ _p ∈ univ.image f, 2 := by
              simp [mul_comm]
          _ < ∑ p ∈ univ.image f, (univ.filter (fun i => f i = p)).card :=
              sum_lt_sum hge2 ⟨p0, hp0, hp0_gt⟩
          _ = 2 * k := hsum
      omega
    let lowSets := (range k).biUnion fun s => S.powersetCard s
    have hmaps : ∀ f ∈ Rest, univ.image f ∈ lowSets := by
      intro f hf
      refine mem_biUnion.mpr ⟨(univ.image f).card,
        mem_range.mpr (hcard_lt f hf), ?_⟩
      rw [mem_powersetCard]
      refine ⟨?_, rfl⟩
      intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      simp only [Rest, mem_filter, Finset.mem_sdiff, Fintype.mem_piFinset] at hf
      exact hf.1.1 i
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ A ∈ lowSets, ∑ f ∈ Rest.filter (fun f => univ.image f = A),
            ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ)
        ≤ ∑ s ∈ range k, ∑ A ∈ S.powersetCard s,
            ∑ f ∈ Rest.filter (fun f => univ.image f = A),
              ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_sum (range k) (fun s => S.powersetCard s)
            (fun A => ∑ f ∈ Rest.filter (fun f => univ.image f = A),
              ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ))
            (fun _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
      _ ≤ ∑ s ∈ range k, ((s : ℝ) ^ (2 * k)) * W ^ s := by
          refine sum_le_sum fun s _ => ?_
          have hinner : ∀ A ∈ S.powersetCard s,
              ∑ f ∈ Rest.filter (fun f => univ.image f = A),
                ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ) ≤
              ((s : ℝ) ^ (2 * k)) * ∏ p ∈ A, (2 : ℝ) / (p : ℝ) := by
            intro A hA
            have hconst : ∑ f ∈ Rest.filter (fun f => univ.image f = A),
                ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ) =
                ((Rest.filter (fun f => univ.image f = A)).card : ℝ) *
                  ∏ p ∈ A, (2 : ℝ) / (p : ℝ) := by
              calc _ = ∑ _f ∈ Rest.filter (fun f => univ.image f = A),
                    ∏ p ∈ A, (2 : ℝ) / (p : ℝ) := by
                    refine sum_congr rfl fun f hf => ?_
                    rw [(mem_filter.mp hf).2]
                _ = _ := by simp
            rw [hconst]
            have hcard_le : ((Rest.filter (fun f => univ.image f = A)).card : ℝ) ≤
                (s : ℝ) ^ (2 * k) := by
              have hsubA : Rest.filter (fun f => univ.image f = A) ⊆
                  Fintype.piFinset (fun _ : Fin (2 * k) => A) := by
                intro f hf
                rw [mem_filter] at hf
                rw [Fintype.mem_piFinset]
                intro i
                rw [← hf.2]
                exact mem_image_of_mem f (mem_univ i)
              have hnat : (Rest.filter (fun f => univ.image f = A)).card ≤ s ^ (2 * k) := by
                calc (Rest.filter (fun f => univ.image f = A)).card
                    ≤ (Fintype.piFinset (fun _ : Fin (2 * k) => A)).card := card_le_card hsubA
                  _ = A.card ^ (2 * k) := by
                      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
                  _ = s ^ (2 * k) := by rw [(mem_powersetCard.mp hA).2]
              exact_mod_cast hnat
            exact mul_le_mul_of_nonneg_right hcard_le (prod_nonneg fun _ _ => by positivity)
          calc ∑ A ∈ S.powersetCard s,
                  ∑ f ∈ Rest.filter (fun f => univ.image f = A),
                    ∏ p ∈ univ.image f, (2 : ℝ) / (p : ℝ)
              ≤ ∑ A ∈ S.powersetCard s, ((s : ℝ) ^ (2 * k)) * ∏ p ∈ A, (2 : ℝ) / (p : ℝ) :=
                sum_le_sum hinner
            _ = ((s : ℝ) ^ (2 * k)) * ∑ A ∈ S.powersetCard s, ∏ p ∈ A, (2 : ℝ) / (p : ℝ) :=
                (mul_sum _ _ _).symm
            _ ≤ ((s : ℝ) ^ (2 * k)) * W ^ s :=
                mul_le_mul_of_nonneg_left
                  (sum_powersetCard_prod_le (fun _ _ => by positivity) s) (by positivity)
      _ ≤ ∑ s ∈ range k, ((s : ℝ) ^ (2 * k)) * W ^ (k - 1) := by
          refine sum_le_sum fun s hs => ?_
          have hslt : s ≤ k - 1 := by rw [mem_range] at hs; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 hslt) (by positivity)
      _ = Clow * W ^ (k - 1) := by rw [← sum_mul]
  have hmom_split : momentMain (2 * k) S = pairSum k S +
      ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 * k) => S) \ pairMaps k S, tupleWeight (2 * k) f := by
    unfold momentMain
    rw [← sum_sdiff hpair_sub, hpair_eq, add_comm]
  have hlower : gaussMoment (2 * k) * W ^ k - Cp * W ^ (k - 1) ≤ momentMain (2 * k) S := by
    have := hCp S hS hW1
    linarith
  have hupper : momentMain (2 * k) S ≤ gaussMoment (2 * k) * W ^ k + Clow * W ^ (k - 1) := by
    have := pairSum_le k S
    linarith
  cases k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, div_one, zero_tsub] at *
    have hClow0 : Clow = 0 := by simp [Clow]
    have hpair0 : pairSum 0 S = 1 := pairSum_zero S
    have hrest0 : ∑ f ∈ Fintype.piFinset (fun _ : Fin 0 => S) \ pairMaps 0 S,
        tupleWeight 0 f = 0 := by
      have : Fintype.piFinset (fun _ : Fin 0 => S) \ pairMaps 0 S = ∅ := by
        ext f
        simp only [Finset.mem_sdiff, notMem_empty, iff_false]
        rintro ⟨hf, hnot⟩
        apply hnot
        refine mem_pairMaps_iff.mpr ⟨Fintype.mem_piFinset.mp hf, fun p hp => ?_⟩
        rcases mem_image.mp hp with ⟨i, _, _⟩
        exact i.elim0
      rw [this]; simp
    rw [hmom_split, hpair0, hrest0, add_zero]
    simp [gaussMoment]
    positivity
  | succ m =>
    have hpow_div : W ^ m / W ^ (m + 1) = 1 / W := by
      rw [pow_succ]
      field_simp
    rw [abs_le]
    have hdiv_low : gaussMoment (2 * (m + 1)) - Cp / W ≤ momentMain (2 * (m + 1)) S / W ^ (m + 1) := by
      rw [le_div_iff₀ hW_pow_pos]
      have : (gaussMoment (2 * (m + 1)) - Cp / W) * W ^ (m + 1) =
          gaussMoment (2 * (m + 1)) * W ^ (m + 1) - Cp * W ^ m := by
        rw [pow_succ]; field_simp
      rw [this]
      simpa only [Nat.add_sub_cancel] using hlower
    have hdiv_up : momentMain (2 * (m + 1)) S / W ^ (m + 1) ≤ gaussMoment (2 * (m + 1)) + Clow / W := by
      rw [div_le_iff₀ hW_pow_pos]
      have : (gaussMoment (2 * (m + 1)) + Clow / W) * W ^ (m + 1) =
          gaussMoment (2 * (m + 1)) * W ^ (m + 1) + Clow * W ^ m := by
        rw [pow_succ]; field_simp
      rw [this]
      simpa only [Nat.add_sub_cancel] using hupper
    have hmax1 : Cp / W ≤ max Cp Clow / W := div_le_div_of_nonneg_right (le_max_left _ _) hW_pos.le
    have hmax2 : Clow / W ≤ max Cp Clow / W := div_le_div_of_nonneg_right (le_max_right _ _) hW_pos.le
    constructor <;> linarith
private def rootNat (m N : ℕ) : ℕ :=
  ((range (N + 1)).filter (fun y => y ^ m ≤ N)).sup id
private lemma rootNat_pow_le {m N : ℕ} (hm : 1 ≤ m) : rootNat m N ^ m ≤ N := by
  unfold rootNat
  have hmem : 0 ∈ (range (N + 1)).filter (fun y => y ^ m ≤ N) := by
    rw [mem_filter, mem_range]
    exact ⟨Nat.succ_pos N, by rw [zero_pow (by omega)]; exact Nat.zero_le N⟩
  set s := (range (N + 1)).filter (fun y => y ^ m ≤ N)
  have hne : s.Nonempty := ⟨0, hmem⟩
  obtain ⟨y, hy, hyeq⟩ := exists_mem_eq_sup s hne id
  rw [hyeq]
  exact (mem_filter.mp hy).2
private lemma lt_succ_rootNat_pow {m N : ℕ} (hm : 1 ≤ m) : N < (rootNat m N + 1) ^ m := by
  by_contra hle
  push Not at hle
  have hy_le : rootNat m N + 1 ≤ N := by
    have : rootNat m N + 1 ≤ (rootNat m N + 1) ^ m := Nat.le_self_pow (by omega) _
    exact this.trans hle
  have hmem : rootNat m N + 1 ∈ (range (N + 1)).filter (fun y => y ^ m ≤ N) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hle⟩
  have hle' : rootNat m N + 1 ≤ rootNat m N := le_sup (f := id) hmem
  omega
private lemma le_rootNat_of_pow_le {m N Y : ℕ} (hm : 1 ≤ m) (hY : Y ^ m ≤ N) :
    Y ≤ rootNat m N := by
  have hYN : Y ≤ N := (Nat.le_self_pow (by omega) Y).trans hY
  have hmem : Y ∈ (range (N + 1)).filter (fun y => y ^ m ≤ N) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hY⟩
  exact le_sup (f := id) hmem
private lemma moment_normalized_tendsto (r D : ℕ) (hr : r ≤ D) :
    Tendsto (fun N : ℕ =>
      let y := rootNat (2 * D + 2) N
      let W := ∑ p ∈ oddSmallPrimes y, (2 : ℝ) / (p : ℝ)
      (∑ n ∈ Icc 1 N, (Xsum y n / sqrt W) ^ r) / (N : ℝ))
      atTop (nhds (gaussMoment r)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let m := 2 * D + 2
  have hm1 : 1 ≤ m := by omega
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | hodd
  · have hr2k : r = 2 * k := by omega
    subst hr2k
    obtain ⟨C, hC_nn, hC⟩ := momentMain_even_bound k
    obtain ⟨Y1, hY1⟩ := sum_oddSmallPrimes_inv_unbounded (max 1 (2 * C / η))
    let Y := max (max Y1 3) (Nat.ceil (sqrt (4 / η)) + 1)
    refine ⟨Y ^ m + 1, fun N hN => ?_⟩
    set y := rootNat m N
    set S := oddSmallPrimes y
    set W := ∑ p ∈ S, (2 : ℝ) / (p : ℝ)
    have hyY : Y ≤ y := le_rootNat_of_pow_le hm1 (by omega)
    have hy3 : 3 ≤ y := le_trans (le_trans (le_max_right Y1 3) (le_max_left _ _)) hyY
    have hyY1 : Y1 ≤ y := le_trans (le_trans (le_max_left Y1 3) (le_max_left _ _)) hyY
    have hSsub : oddSmallPrimes Y1 ⊆ S := by
      intro p hp
      dsimp only [S, oddSmallPrimes] at hp ⊢
      rw [mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hyY1⟩, hp.2⟩
    have hW_gt : 2 * max 1 (2 * C / η) < W := by
      have h1 : ∑ p ∈ oddSmallPrimes Y1, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => by positivity)
      have hW_eq : W = 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      rw [hW_eq]; linarith
    have hW1 : 1 ≤ W := by
      have : (1 : ℝ) ≤ max 1 (2 * C / η) := le_max_left _ _
      linarith
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
    have hS1 : ∀ p ∈ S, 1 ≤ p := fun p hp => by
      have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega
    have hpow_rew : (∑ n ∈ Icc 1 N, (Xsum y n / sqrt W) ^ (2 * k)) / (N : ℝ) =
        ((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) / W ^ k := by
      have hsqrt : sqrt W ^ (2 * k) = W ^ k := by
        rw [pow_mul, sq_sqrt hW_pos.le]
      simp_rw [div_pow, hsqrt, ← sum_div]
      ring
    rw [dist_eq, hpow_rew]
    have h1 := moment_approx_main (2 * k) y N hy3 (by omega)
    have h2 := hC S hS1 hW1
    have hErr1 : 2 * (y : ℝ) ^ (2 * (2 * k)) / (N : ℝ) / W ^ k < η / 2 := by
      have hy_pow_le : (y : ℝ) ^ (2 * (2 * k)) * (y : ℝ) ^ 2 ≤ (N : ℝ) := by
        have hnat : y ^ (2 * (2 * k)) * y ^ 2 ≤ N := by
          calc y ^ (2 * (2 * k)) * y ^ 2 = y ^ (4 * k + 2) := by rw [← pow_add]; congr 1; omega
            _ ≤ y ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ N := rootNat_pow_le hm1
        exact_mod_cast hnat
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdiv_le : 2 * (y : ℝ) ^ (2 * (2 * k)) / (N : ℝ) ≤ 2 / (y : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hN_pos (pow_pos hy_pos 2)]
        nlinarith
      have hWk1 : (1 : ℝ) ≤ W ^ k := one_le_pow₀ hW1
      have hdiv2 : 2 * (y : ℝ) ^ (2 * (2 * k)) / (N : ℝ) / W ^ k ≤ 2 / (y : ℝ) ^ 2 := by
        calc _ ≤ (2 * (y : ℝ) ^ (2 * (2 * k)) / (N : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hWk1
          _ = 2 * (y : ℝ) ^ (2 * (2 * k)) / (N : ℝ) := div_one _
          _ ≤ 2 / (y : ℝ) ^ 2 := hdiv_le
      have hy_gt : sqrt (4 / η) < (y : ℝ) := by
        have h1' : (Nat.ceil (sqrt (4 / η)) + 1 : ℕ) ≤ y :=
          le_trans (le_max_right _ _) hyY
        have h2' : sqrt (4 / η) ≤ (Nat.ceil (sqrt (4 / η)) : ℝ) := Nat.le_ceil _
        have h3' : (Nat.ceil (sqrt (4 / η)) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast h1'
        linarith
      have hysq_gt : 4 / η < (y : ℝ) ^ 2 := by
        have hnn : 0 ≤ sqrt (4 / η) := sqrt_nonneg _
        have hlt : sqrt (4 / η) ^ 2 < (y : ℝ) ^ 2 := by nlinarith
        rwa [sq_sqrt (by positivity)] at hlt
      have : 2 / (y : ℝ) ^ 2 < η / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hη).mp hysq_gt
        linarith
      linarith
    have hErr2 : C / W < η / 2 := by
      have hCW : 2 * (2 * C / η) < W :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right 1 (2 * C / η)) (by norm_num)) hW_gt
      rw [div_lt_iff₀ hW_pos]
      have : 2 * C / η < W := by
        have : (0 : ℝ) ≤ 2 * C / η := by positivity
        linarith
      have := (div_lt_iff₀ hη).mp this
      linarith
    have htri : |((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) / W ^ k - gaussMoment (2 * k)| ≤
        |((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) - momentMain (2 * k) S| / W ^ k +
          |momentMain (2 * k) S / W ^ k - gaussMoment (2 * k)| := by
      have hsub : ((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) / W ^ k - gaussMoment (2 * k) =
          (((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) - momentMain (2 * k) S) / W ^ k +
            (momentMain (2 * k) S / W ^ k - gaussMoment (2 * k)) := by ring
      rw [hsub]
      calc _ ≤ |(((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) - momentMain (2 * k) S) / W ^ k| +
              |momentMain (2 * k) S / W ^ k - gaussMoment (2 * k)| := abs_add_le _ _
        _ = _ := by rw [abs_div, abs_of_pos (pow_pos hW_pos k)]
    have h1' : |((∑ n ∈ Icc 1 N, Xsum y n ^ (2 * k)) / (N : ℝ)) - momentMain (2 * k) S| / W ^ k ≤
        2 * (y : ℝ) ^ (2 * (2 * k)) / (N : ℝ) / W ^ k :=
      div_le_div_of_nonneg_right h1 (pow_nonneg hW_pos.le k)
    linarith
  · -- Odd r: gaussMoment r = 0 and momentMain r S = 0
    have hgm0 : gaussMoment r = 0 := by
      rcases hodd with ⟨k, rfl⟩
      clear hr
      induction k with
      | zero => simp [gaussMoment]
      | succ k ih =>
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [this, gaussMoment, ih, mul_zero]
    obtain ⟨Y1, hY1⟩ := sum_oddSmallPrimes_inv_unbounded 1
    let Y := max (max Y1 3) (Nat.ceil (sqrt (2 / η)) + 1)
    refine ⟨Y ^ m + 1, fun N hN => ?_⟩
    set y := rootNat m N
    set S := oddSmallPrimes y
    set W := ∑ p ∈ S, (2 : ℝ) / (p : ℝ)
    have hyY : Y ≤ y := le_rootNat_of_pow_le hm1 (by omega)
    have hy3 : 3 ≤ y := le_trans (le_trans (le_max_right Y1 3) (le_max_left _ _)) hyY
    have hyY1 : Y1 ≤ y := le_trans (le_trans (le_max_left Y1 3) (le_max_left _ _)) hyY
    have hSsub : oddSmallPrimes Y1 ⊆ S := by
      intro p hp
      dsimp only [S, oddSmallPrimes] at hp ⊢
      rw [mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hyY1⟩, hp.2⟩
    have hW1 : 1 ≤ W := by
      have h1 : ∑ p ∈ oddSmallPrimes Y1, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => by positivity)
      have hW_eq : W = 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      rw [hW_eq]; linarith
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
    have hsqrt_ge1 : 1 ≤ sqrt W := by
      rw [← sqrt_one]; exact sqrt_le_sqrt hW1
    have hpow_rew : (∑ n ∈ Icc 1 N, (Xsum y n / sqrt W) ^ r) / (N : ℝ) =
        ((∑ n ∈ Icc 1 N, Xsum y n ^ r) / (N : ℝ)) / sqrt W ^ r := by
      simp_rw [div_pow, ← sum_div]; ring
    rw [dist_eq, hgm0, sub_zero, hpow_rew, abs_div,
      abs_of_pos (pow_pos (sqrt_pos.mpr hW_pos) r)]
    have h1 := moment_approx_main r y N hy3 (by omega)
    rw [momentMain_odd hodd S, sub_zero] at h1
    have hdiv_le : |(∑ n ∈ Icc 1 N, Xsum y n ^ r) / (N : ℝ)| / sqrt W ^ r ≤
        2 * (y : ℝ) ^ (2 * r) / (N : ℝ) := by
      calc _ ≤ (2 * (y : ℝ) ^ (2 * r) / (N : ℝ)) / sqrt W ^ r :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ (2 * (y : ℝ) ^ (2 * r) / (N : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (one_le_pow₀ hsqrt_ge1)
        _ = 2 * (y : ℝ) ^ (2 * r) / (N : ℝ) := div_one _
    have hy_pow_le : (y : ℝ) ^ (2 * r) * (y : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hnat : y ^ (2 * r) * y ^ 2 ≤ N := by
        calc y ^ (2 * r) * y ^ 2 = y ^ (2 * r + 2) := by rw [← pow_add]
          _ ≤ y ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ N := rootNat_pow_le hm1
      exact_mod_cast hnat
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2 : 2 * (y : ℝ) ^ (2 * r) / (N : ℝ) ≤ 2 / (y : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hN_pos (pow_pos hy_pos 2)]
      nlinarith
    have hy_gt : sqrt (2 / η) < (y : ℝ) := by
      have h1' : (Nat.ceil (sqrt (2 / η)) + 1 : ℕ) ≤ y := le_trans (le_max_right _ _) hyY
      have h2' : sqrt (2 / η) ≤ (Nat.ceil (sqrt (2 / η)) : ℝ) := Nat.le_ceil _
      have h3' : (Nat.ceil (sqrt (2 / η)) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast h1'
      linarith
    have hysq_gt : 2 / η < (y : ℝ) ^ 2 := by
      have hnn : 0 ≤ sqrt (2 / η) := sqrt_nonneg _
      have hlt : sqrt (2 / η) ^ 2 < (y : ℝ) ^ 2 := by nlinarith
      rwa [sq_sqrt (by positivity)] at hlt
    have h3 : 2 / (y : ℝ) ^ 2 < η := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hη).mp hysq_gt
      linarith
    linarith
theorem density_zero :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (((Icc 1 N).filter (fun k => k.divisors.card = (k + 1).divisors.card)).card : ℝ) ≤
        ε * (N : ℝ) := by
  intro ε hε
  obtain ⟨P, δ, hδ, hP_nn, hP_ge1, hP_E⟩ := exists_barrier_poly (show 0 < ε / 4 by linarith)
  let D := P.natDegree
  let m := 2 * D + 2
  have hm1 : 1 ≤ m := by omega
  let A : ℕ := Nat.ceil (16 / ε) + 1
  have hA_gt : 16 / ε < (A : ℝ) := by
    have h1 : 16 / ε ≤ (Nat.ceil (16 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (A : ℝ) = (Nat.ceil (16 / ε) : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := lt_trans (by positivity) hA_gt
  have hPoly_lim : Tendsto (fun N : ℕ =>
      let y := rootNat m N
      let W := ∑ p ∈ oddSmallPrimes y, (2 : ℝ) / (p : ℝ)
      (∑ n ∈ Icc 1 N, P.eval (Xsum y n / sqrt W)) / (N : ℝ))
      atTop (nhds (gaussE P)) := by
    have hrew : ∀ N : ℕ,
        (let y := rootNat m N
         let W := ∑ p ∈ oddSmallPrimes y, (2 : ℝ) / (p : ℝ)
         (∑ n ∈ Icc 1 N, P.eval (Xsum y n / sqrt W)) / (N : ℝ)) =
        ∑ r ∈ range (D + 1),
          P.coeff r * (let y := rootNat m N
            let W := ∑ p ∈ oddSmallPrimes y, (2 : ℝ) / (p : ℝ)
            (∑ n ∈ Icc 1 N, (Xsum y n / sqrt W) ^ r) / (N : ℝ)) := by
      intro N
      dsimp only
      set y := rootNat m N
      set W := ∑ p ∈ oddSmallPrimes y, (2 : ℝ) / (p : ℝ)
      have heval : ∀ n : ℕ, P.eval (Xsum y n / sqrt W) =
          ∑ r ∈ range (D + 1), P.coeff r * (Xsum y n / sqrt W) ^ r := fun n =>
        P.eval_eq_sum_range (Xsum y n / sqrt W)
      simp_rw [heval]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_sum, mul_div_assoc]
    simp_rw [hrew]
    rw [gaussE_eq_sum_range]
    refine tendsto_finsetSum (range (D + 1)) fun r hr => ?_
    have hrD : r ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hr)
    exact (moment_normalized_tendsto r D hrD).const_mul (P.coeff r)
  have hEv_poly : ∀ᶠ N : ℕ in atTop,
      (let y := rootNat m N
       let W := ∑ p ∈ oddSmallPrimes y, (2 : ℝ) / (p : ℝ)
       (∑ n ∈ Icc 1 N, P.eval (Xsum y n / sqrt W)) / (N : ℝ)) ≤ ε / 2 := by
    have hlt : gaussE P < ε / 2 := by linarith
    exact (hPoly_lim.eventually (gt_mem_nhds hlt)).mono fun N hN => le_of_lt hN
  let Bbound : ℝ := ((2 * (1 + (m : ℝ) + (A : ℝ))) / δ) ^ 2 + 1
  obtain ⟨Y0, hY0⟩ := sum_oddSmallPrimes_inv_unbounded Bbound
  let Ymin := max Y0 (2 ^ (m + 1))
  filter_upwards [hEv_poly, Filter.eventually_ge_atTop (max 1 (Ymin ^ m))] with N hPoly hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set y := rootNat m N
  set S := oddSmallPrimes y
  set W := ∑ p ∈ S, (2 : ℝ) / (p : ℝ)
  have hy_ge : Ymin ≤ y := le_rootNat_of_pow_le hm1 (le_trans (le_max_right _ _) hN)
  have hy_pow : 2 ^ (m + 1) ≤ y := le_trans (le_max_right _ _) hy_ge
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow (m + 1) 2 (by norm_num)) hy_pow
  have hY0_le : Y0 ≤ y := le_trans (le_max_left _ _) hy_ge
  have hN_lt_ypow : N + 1 < y ^ (m + 1) := by
    have h1 : N < (y + 1) ^ m := lt_succ_rootNat_pow hm1
    have h2 : (y + 1) ^ m ≤ (2 * y) ^ m := Nat.pow_le_pow_left (by omega) m
    have h3 : (2 * y) ^ m = 2 ^ m * y ^ m := mul_pow 2 y m
    have h4 : 2 ^ m < y :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)) hy_pow
    have h5 : 2 ^ m * y ^ m < y * y ^ m := Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos hy1)
    have h6 : y * y ^ m = y ^ (m + 1) := (pow_succ' y m).symm
    omega
  have hW_gt : Bbound < W := by
    have hsub : oddSmallPrimes Y0 ⊆ S := by
      intro p hp
      dsimp only [S, oddSmallPrimes] at hp ⊢
      rw [mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hY0_le⟩, hp.2⟩
    have h1 : ∑ p ∈ oddSmallPrimes Y0, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hW_eq : W = 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
    have hB_nn : 0 ≤ Bbound := by positivity
    rw [hW_eq]; linarith
  have hW_pos : 0 < W := lt_of_le_of_lt (by positivity) hW_gt
  have hratio : (2 * (1 + (m : ℝ) + (A : ℝ))) / sqrt W ≤ δ := by
    have hsq_lt : ((2 * (1 + (m : ℝ) + (A : ℝ))) / δ) ^ 2 < W := by
      have : ((2 * (1 + (m : ℝ) + (A : ℝ))) / δ) ^ 2 < Bbound := by simp [Bbound]
      linarith
    have hsqrt_gt : (2 * (1 + (m : ℝ) + (A : ℝ))) / δ < sqrt W := by
      rw [← sqrt_sq (by positivity : 0 ≤ (2 * (1 + (m : ℝ) + (A : ℝ))) / δ)]
      exact sqrt_lt_sqrt (by positivity) hsq_lt
    rw [div_le_iff₀ (sqrt_pos.mpr hW_pos)]
    have := (div_lt_iff₀ hδ).mp hsqrt_gt
    linarith
  let Match := (Icc 1 N).filter (fun k => k.divisors.card = (k + 1).divisors.card)
  let Bad := (Icc 1 N).filter (fun k => A < sqWeight k ∨ A < sqWeight (k + 1))
  let Good := Match.filter (fun k => sqWeight k ≤ A ∧ sqWeight (k + 1) ≤ A)
  have hMatch_sub : Match ⊆ Bad ∪ Good := by
    intro k hk
    by_cases h : sqWeight k ≤ A ∧ sqWeight (k + 1) ≤ A
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, h⟩)
    · rw [mem_filter] at hk
      exact mem_union_left _ (mem_filter.mpr ⟨hk.1, by omega⟩)
  have hBad_card : (Bad.card : ℝ) ≤ (ε / 2) * (N : ℝ) := by
    have hsum_bad : (Bad.card : ℝ) * (A : ℝ) ≤
        ∑ k ∈ Icc 1 N, ((sqWeight k : ℝ) + (sqWeight (k + 1) : ℝ)) := by
      calc (Bad.card : ℝ) * (A : ℝ)
          = ∑ _k ∈ Bad, (A : ℝ) := by simp
        _ ≤ ∑ k ∈ Bad, ((sqWeight k : ℝ) + (sqWeight (k + 1) : ℝ)) := by
            refine sum_le_sum fun k hk => ?_
            have hcond := (mem_filter.mp hk).2
            rcases hcond with h1 | h2
            · have : (A : ℝ) ≤ (sqWeight k : ℝ) := by exact_mod_cast h1.le
              have : (0 : ℝ) ≤ (sqWeight (k + 1) : ℝ) := by positivity
              linarith
            · have : (A : ℝ) ≤ (sqWeight (k + 1) : ℝ) := by exact_mod_cast h2.le
              have : (0 : ℝ) ≤ (sqWeight k : ℝ) := by positivity
              linarith
        _ ≤ ∑ k ∈ Icc 1 N, ((sqWeight k : ℝ) + (sqWeight (k + 1) : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hsum1 : ∑ k ∈ Icc 1 N, (sqWeight k : ℝ) ≤ 2 * (N + 1 : ℝ) := by
      have hsub : Icc 1 N ⊆ Icc 1 (N + 1) :=
        Finset.Icc_subset_Icc_right (Nat.le_succ N)
      calc ∑ k ∈ Icc 1 N, (sqWeight k : ℝ)
          ≤ ∑ k ∈ Icc 1 (N + 1), (sqWeight k : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 * ((N + 1 : ℕ) : ℝ) := sum_sqWeight_le (N + 1)
        _ = 2 * (N + 1 : ℝ) := by push_cast; rfl
    have hsum2 : ∑ k ∈ Icc 1 N, (sqWeight (k + 1) : ℝ) ≤ 2 * (N + 1 : ℝ) := by
      have hshift : ∑ k ∈ Icc 1 N, (sqWeight (k + 1) : ℝ) =
          ∑ j ∈ Icc 2 (N + 1), (sqWeight j : ℝ) := by
        refine sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Icc] at hk ⊢; omega
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro j hj
          simp only [mem_coe, mem_Icc] at hj
          exact ⟨j - 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
        · intro k _; rfl
      rw [hshift]
      have hsub : Icc 2 (N + 1) ⊆ Icc 1 (N + 1) :=
        Finset.Icc_subset_Icc_left (by norm_num)
      calc ∑ j ∈ Icc 2 (N + 1), (sqWeight j : ℝ)
          ≤ ∑ j ∈ Icc 1 (N + 1), (sqWeight j : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 * ((N + 1 : ℕ) : ℝ) := sum_sqWeight_le (N + 1)
        _ = 2 * (N + 1 : ℝ) := by push_cast; rfl
    rw [sum_add_distrib] at hsum_bad
    have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hA_mul : 16 < ε * (A : ℝ) := by
      have := (div_lt_iff₀ hε).mp hA_gt
      linarith
    have hbound : (Bad.card : ℝ) * (A : ℝ) ≤ 8 * (N : ℝ) := by linarith
    have hbound2 : (Bad.card : ℝ) * (A : ℝ) ≤ (ε / 2) * (N : ℝ) * (A : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hbound2 hA_pos
  have hGood_card : (Good.card : ℝ) ≤ (ε / 2) * (N : ℝ) := by
    have hGood_sub : Good ⊆ Icc 1 N :=
      (filter_subset _ _).trans (filter_subset _ _)
    have hGood_le_sum : (Good.card : ℝ) ≤
        ∑ n ∈ Icc 1 N, P.eval (Xsum y n / sqrt W) := by
      calc (Good.card : ℝ) = ∑ _n ∈ Good, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Good, P.eval (Xsum y n / sqrt W) := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_filter, mem_filter, mem_Icc] at hk
            rcases hk with ⟨⟨⟨hk1, hkN⟩, hdiv_eq⟩, hsq1, hsq2⟩
            have hv2_eq : v2d k = v2d (k + 1) := by unfold v2d; rw [hdiv_eq]
            have ha1 := abs_v2d_sub_omegaSmall_le hk1 hy1 (by omega : k < y ^ (m + 1))
            have ha2 := abs_v2d_sub_omegaSmall_le (by omega : 1 ≤ k + 1) hy1
              (by omega : k + 1 < y ^ (m + 1))
            have hX_le : |Xsum y k| ≤ 2 * (1 + (m : ℝ) + (A : ℝ)) := by
              rw [Xsum_eq_diff]
              have hdiff : (omegaSmall y k : ℝ) - (omegaSmall y (k + 1) : ℝ) =
                  ((v2d (k + 1) : ℝ) - (omegaSmall y (k + 1) : ℝ)) -
                    ((v2d k : ℝ) - (omegaSmall y k : ℝ)) := by
                rw [hv2_eq]; ring
              rw [hdiff]
              have h1 : (sqWeight k : ℝ) ≤ (A : ℝ) := by exact_mod_cast hsq1
              have h2 : (sqWeight (k + 1) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hsq2
              have htri := abs_sub ((v2d (k + 1) : ℝ) - (omegaSmall y (k + 1) : ℝ))
                ((v2d k : ℝ) - (omegaSmall y k : ℝ))
              linarith
            have hnorm_le : |Xsum y k / sqrt W| ≤ δ := by
              rw [abs_div, abs_of_pos (sqrt_pos.mpr hW_pos)]
              calc |Xsum y k| / sqrt W
                  ≤ (2 * (1 + (m : ℝ) + (A : ℝ))) / sqrt W :=
                    div_le_div_of_nonneg_right hX_le (sqrt_nonneg W)
                _ ≤ δ := hratio
            exact hP_ge1 _ hnorm_le
        _ ≤ ∑ n ∈ Icc 1 N, P.eval (Xsum y n / sqrt W) :=
            sum_le_sum_of_subset_of_nonneg hGood_sub (fun n _ _ => hP_nn _)
    have hsum_bound : ∑ n ∈ Icc 1 N, P.eval (Xsum y n / sqrt W) ≤ (ε / 2) * (N : ℝ) := by
      exact (div_le_iff₀ hN_pos).mp hPoly
    exact hGood_le_sum.trans hsum_bound
  have htotal : (Match.card : ℝ) ≤ (Bad.card : ℝ) + (Good.card : ℝ) := by
    have hnat : Match.card ≤ Bad.card + Good.card :=
      (card_le_card hMatch_sub).trans (card_union_le Bad Good)
    exact_mod_cast hnat
  linarith
end A005237DensityZero

theorem OMA.solution : OMA.R_oeis_a005237_R1.H2 := A005237DensityZero.density_zero
