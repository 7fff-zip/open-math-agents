import OMAStatements.S_oeis_a329354
import Mathlib

namespace OMA.P_oeis_a329354

open Filter Topology

private def P (x : ℕ) : Finset ℕ := (Finset.Icc 1 x).filter Nat.Prime

private def F (x : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 x, d * d.primeFactors.card

private noncomputable def S_prime (x : ℕ) : ℝ := ∑ p ∈ P x, (1 : ℝ) / (p : ℝ)

private lemma sum_a_eq_sum_F (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a329354.a k = ∑ m ∈ Finset.Icc 1 n, F (n / m) := by
  simp only [OMA.S_oeis_a329354.a, F, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 / x.2, x.2⟩) (fun y => ⟨y.1 * y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, ne_eq] at hx ⊢
    rcases hx with ⟨⟨hx1_ge, hx1_le⟩, hdvd, hne⟩
    have hx2_pos : 0 < x.2 := Nat.pos_of_ne_zero (fun h => hne (zero_dvd_iff.mp (h ▸ hdvd)))
    have hx2_le : x.2 ≤ x.1 := Nat.le_of_dvd hx1_ge hdvd
    have hq_pos : 0 < x.1 / x.2 := Nat.div_pos hx2_le hx2_pos
    refine ⟨⟨hq_pos, le_trans (Nat.div_le_self x.1 x.2) hx1_le⟩, hx2_pos, ?_⟩
    rw [Nat.le_div_iff_mul_le hq_pos]
    calc
      x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
      _ ≤ n := hx1_le
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, ne_eq] at hy ⊢
    rcases hy with ⟨⟨hy1_ge, hy1_le⟩, hy2_ge, hy2_le⟩
    have hmul_le : y.1 * y.2 ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hy1_ge).mp hy2_le
    have hmul_pos : 0 < y.1 * y.2 := Nat.mul_pos hy1_ge hy2_ge
    exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_left y.2 y.1, hmul_pos.ne'⟩
  · intro x hx
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
    exact Sigma.ext (Nat.div_mul_cancel hx.2.1) (heq_of_eq rfl)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    exact Sigma.ext (Nat.mul_div_cancel y.1 hy.2.1) (heq_of_eq rfl)
  · intro x _
    rfl

private lemma F_eq_sum_P (x : ℕ) :
    F x = ∑ p ∈ P x, p * ∑ j ∈ Finset.Icc 1 (x / p), j := by
  have hL : F x = ∑ u ∈ (Finset.Icc 1 x).sigma Nat.primeFactors, u.1 := by
    rw [F]
    have hL0 : ∑ d ∈ Finset.Icc 1 x, d * d.primeFactors.card =
        ∑ d ∈ Finset.Icc 1 x, ∑ _p ∈ d.primeFactors, d :=
      Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hL0, Finset.sum_sigma']
  have hR : ∑ p ∈ P x, p * ∑ j ∈ Finset.Icc 1 (x / p), j =
      ∑ v ∈ (P x).sigma (fun p => Finset.Icc 1 (x / p)), v.1 * v.2 := by
    simp only [Finset.mul_sum, Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_nbij' (fun u => ⟨u.2, u.1 / u.2⟩) (fun v => ⟨v.1 * v.2, v.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primeFactors, ne_eq, P,
      Finset.mem_filter] at hu ⊢
    rcases hu with ⟨⟨hu1_ge, hu1_le⟩, hp, hdvd, _⟩
    have hu2_le : u.2 ≤ u.1 := Nat.le_of_dvd hu1_ge hdvd
    exact ⟨⟨⟨hp.one_le, le_trans hu2_le hu1_le⟩, hp⟩,
      Nat.div_pos hu2_le hp.pos, Nat.div_le_div_right hu1_le⟩
  · intro v hv
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_primeFactors, ne_eq] at hv ⊢
    rcases hv with ⟨⟨⟨hv1_ge, _⟩, hp⟩, hv2_ge, hv2_le⟩
    have hmul_pos : 0 < v.1 * v.2 := Nat.mul_pos hv1_ge hv2_ge
    have hmul_le : v.1 * v.2 ≤ x := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hv1_ge).mp hv2_le
    exact ⟨⟨hmul_pos, hmul_le⟩, hp, dvd_mul_right v.1 v.2, hmul_pos.ne'⟩
  · intro u hu
    simp only [Finset.mem_sigma, Nat.mem_primeFactors] at hu
    exact Sigma.ext (Nat.mul_div_cancel' hu.2.2.1) (heq_of_eq rfl)
  · intro v hv
    simp only [Finset.mem_sigma, P, Finset.mem_filter] at hv
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left v.2 hv.1.2.pos))
  · intro u hu
    simp only [Finset.mem_sigma, Nat.mem_primeFactors] at hu
    exact (Nat.mul_div_cancel' hu.2.2.1).symm

private lemma sum_Icc_one_cast (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    push_cast
    rw [ih]
    ring

private lemma F_approx (x : ℕ) :
    |(F x : ℝ) - (x : ℝ) ^ 2 / 2 * S_prime x| ≤ (x : ℝ) ^ 2 / 2 := by
  have hF : (F x : ℝ) = ∑ p ∈ P x, (p : ℝ) * (((x / p : ℕ) : ℝ) * (((x / p : ℕ) : ℝ) + 1) / 2) := by
    rw [F_eq_sum_P]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_Icc_one_cast]
  have hS : (x : ℝ) ^ 2 / 2 * S_prime x = ∑ p ∈ P x, (x : ℝ) ^ 2 / (2 * (p : ℝ)) := by
    rw [S_prime, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hF, hS, ← Finset.sum_sub_distrib]
  have hterm : ∀ p ∈ P x,
      |(p : ℝ) * (((x / p : ℕ) : ℝ) * (((x / p : ℕ) : ℝ) + 1) / 2) -
          (x : ℝ) ^ 2 / (2 * (p : ℝ))| ≤ (x : ℝ) / 2 := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
    set N := x / p
    set r := x % p
    have hxr : (x : ℝ) = (p : ℝ) * (N : ℝ) + (r : ℝ) := by
      have h := Nat.div_add_mod x p
      exact_mod_cast h.symm
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr_le : (r : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.mod_lt x hp.2.pos).le
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hdiff : (p : ℝ) * ((N : ℝ) * ((N : ℝ) + 1) / 2) - (x : ℝ) ^ 2 / (2 * (p : ℝ)) =
        ((p : ℝ) * (N : ℝ) * ((p : ℝ) - 2 * (r : ℝ)) - (r : ℝ) ^ 2) / (2 * (p : ℝ)) := by
      rw [hxr]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_abs : |(p : ℝ) * (N : ℝ) * ((p : ℝ) - 2 * (r : ℝ)) - (r : ℝ) ^ 2| ≤
        (p : ℝ) * (x : ℝ) := by
      have h1 : 0 ≤ (p : ℝ) * (N : ℝ) * ((p : ℝ) - (r : ℝ)) :=
        mul_nonneg (mul_nonneg hp_pos.le hN_nonneg) (sub_nonneg.mpr hr_le)
      have h2 : 0 ≤ (r : ℝ) * ((p : ℝ) - (r : ℝ)) :=
        mul_nonneg hr_nonneg (sub_nonneg.mpr hr_le)
      have h3 : 0 ≤ (p : ℝ) * (N : ℝ) * (r : ℝ) :=
        mul_nonneg (mul_nonneg hp_pos.le hN_nonneg) hr_nonneg
      have h4 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg (r : ℝ)
      have h5 : 0 ≤ (p : ℝ) * (r : ℝ) := mul_nonneg hp_pos.le hr_nonneg
      rw [abs_le, hxr]
      constructor
      · linarith
      · linarith
    nlinarith
  calc
    |∑ p ∈ P x, ((p : ℝ) * (((x / p : ℕ) : ℝ) * (((x / p : ℕ) : ℝ) + 1) / 2) -
        (x : ℝ) ^ 2 / (2 * (p : ℝ)))|
      ≤ ∑ p ∈ P x, |(p : ℝ) * (((x / p : ℕ) : ℝ) * (((x / p : ℕ) : ℝ) + 1) / 2) -
          (x : ℝ) ^ 2 / (2 * (p : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P x, (x : ℝ) / 2 := Finset.sum_le_sum hterm
    _ = ((P x).card : ℝ) * ((x : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x : ℝ) * ((x : ℝ) / 2) := by
        gcongr
        have hcard : (P x).card ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
        exact_mod_cast hcard
    _ = (x : ℝ) ^ 2 / 2 := by ring

private lemma S_prime_eq_sum_nth (x : ℕ) :
    S_prime x = ∑ i ∈ Finset.range (Nat.count Nat.Prime (x + 1)),
      (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) := by
  rw [S_prime]
  symm
  refine Finset.sum_nbij (Nat.nth Nat.Prime) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hlt := Nat.nth_lt_of_lt_count hi
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  · intro i _ j _ hij
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
  · intro p hp
    rw [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp.2⟩
    simp only [Finset.mem_range, Finset.mem_coe]
    have h1 : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 1) := by
      rw [Nat.count_succ, if_pos hp.2]
      exact Nat.lt_succ_self _
    exact lt_of_lt_of_le h1 (Nat.count_monotone Nat.Prime (Nat.succ_le_succ hp.1.2))
  · intro _ _
    rfl

private lemma S_prime_sub_log_log_tendsto {M : ℝ}
    (hM : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) -
      Real.log (Real.log (Nat.nth Nat.Prime k : ℝ))) atTop (nhds M)) :
    Tendsto (fun x : ℕ => S_prime x - Real.log (Real.log (x : ℝ))) atTop (nhds M) := by
  have hk_bound : ∀ x : ℕ, 6 ≤ x →
      let k := Nat.count Nat.Prime (x + 1) - 1
      k + 1 = Nat.count Nat.Prime (x + 1) ∧
      Nat.nth Nat.Prime k ≤ x ∧ x ≤ 2 * Nat.nth Nat.Prime k ∧ 3 ≤ Nat.nth Nat.Prime k := by
    intro x hx
    have hcnt_pos : 1 ≤ Nat.count Nat.Prime (x + 1) := by
      have h2 : Nat.count Nat.Prime 2 < Nat.count Nat.Prime (2 + 1) := by
        conv_rhs => rw [Nat.count_succ, if_pos Nat.prime_two]
        exact Nat.lt_succ_self _
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) h2)
        (Nat.count_monotone Nat.Prime (by omega))
    set k := Nat.count Nat.Prime (x + 1) - 1
    have hk_succ : k + 1 = Nat.count Nat.Prime (x + 1) := Nat.sub_add_cancel hcnt_pos
    have hpk_le : Nat.nth Nat.Prime k ≤ x :=
      Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (by rw [← hk_succ]; exact Nat.lt_succ_self k))
    have hx_lt : x < Nat.nth Nat.Prime (k + 1) := by
      by_contra hnot
      have hle : Nat.nth Nat.Prime (k + 1) ≤ x := not_lt.mp hnot
      have hq_prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
      have hcnt_q : Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1)) = k + 1 :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
      have hcnt_lt : k + 1 < Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1) + 1) := by
        rw [Nat.count_succ, if_pos hq_prime, hcnt_q]
        exact Nat.lt_succ_self _
      have hcontra := lt_of_lt_of_le hcnt_lt (Nat.count_monotone Nat.Prime (Nat.succ_le_succ hle))
      rw [Nat.succ_eq_add_one, ← hk_succ] at hcontra
      exact Nat.lt_irrefl _ hcontra
    have hpk_prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    obtain ⟨q, hq_prime, hpk_lt_q, hq_le⟩ := Nat.bertrand (Nat.nth Nat.Prime k) hpk_prime.ne_zero
    have hk_lt_q : k < Nat.count Nat.Prime q := by
      have hcnt_pk : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
      have h1 : k < Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) := by
        rw [Nat.count_succ, if_pos hpk_prime, hcnt_pk]
        exact Nat.lt_succ_self _
      exact lt_of_lt_of_le h1 (Nat.count_monotone Nat.Prime hpk_lt_q)
    have hnth_le_q : Nat.nth Nat.Prime (k + 1) ≤ q := by
      calc
        Nat.nth Nat.Prime (k + 1)
          ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
            (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk_lt_q
        _ = q := Nat.nth_count hq_prime
    have hx_le_two : x ≤ 2 * Nat.nth Nat.Prime k := by omega
    have hpk_ge3 : 3 ≤ Nat.nth Nat.Prime k := by omega
    exact ⟨hk_succ, hpk_le, hx_le_two, hpk_ge3⟩
  have hk_tendsto : Tendsto (fun x : ℕ => Nat.count Nat.Prime (x + 1) - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨max 6 (2 * Nat.nth Nat.Prime K + 2), fun x hx => ?_⟩
    have hx6 : 6 ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2 * Nat.nth Nat.Prime K + 2 ≤ x := le_trans (le_max_right _ _) hx
    have h2 := (hk_bound x hx6).2.2.1
    have hlt : Nat.nth Nat.Prime K < Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) := by
      omega
    exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hlt).le
  have hmain_part :
      Tendsto (fun x : ℕ => S_prime x -
        Real.log (Real.log (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ)))
        atTop (nhds M) := by
    have hcomp := hM.comp hk_tendsto
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 6] with x hx
    simp only [Function.comp_apply]
    rw [S_prime_eq_sum_nth, (hk_bound x hx).1]
  have hlog_diff :
      Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) -
        Real.log (Real.log (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ)))
        atTop (nhds 0) := by
    have hpk_tendsto :
        Tendsto (fun x : ℕ => (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ))
          atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨max 6 (2 * N), fun x hx => ?_⟩
      have h2 := (hk_bound x (le_trans (le_max_left _ _) hx)).2.2.1
      have hN : 2 * N ≤ x := le_trans (le_max_right _ _) hx
      omega
    have hbound_tendsto :
        Tendsto (fun x : ℕ => Real.log 2 /
          Real.log (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ))
          atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hpk_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
    · filter_upwards [eventually_ge_atTop 6] with x hx
      obtain ⟨_, hpk_le, _, hpk_ge3⟩ := hk_bound x hx
      have hpk3 : (3 : ℝ) ≤ (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ) := by
        exact_mod_cast hpk_ge3
      have hpk_gt_exp : Real.exp 1 < (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ) :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hpk3
      have hlog_pk_gt1 : 1 < Real.log (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hpk_gt_exp
      have hlog_pk_le : Real.log (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ) ≤
          Real.log (x : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpk_le)
      exact sub_nonneg.mpr (Real.log_le_log (by positivity) hlog_pk_le)
    · filter_upwards [eventually_ge_atTop 6] with x hx
      obtain ⟨_, _, hx_le_two, hpk_ge3⟩ := hk_bound x hx
      set pk : ℝ := (Nat.nth Nat.Prime (Nat.count Nat.Prime (x + 1) - 1) : ℝ)
      have hpk3 : (3 : ℝ) ≤ pk := by
        dsimp only [pk]
        exact_mod_cast hpk_ge3
      have hpk_gt_exp : Real.exp 1 < pk :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hpk3
      have hlog_pk_gt1 : 1 < Real.log pk := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hpk_gt_exp
      have hlog_pk_pos : 0 < Real.log pk := by linarith
      have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
      have hlog_x_le : Real.log (x : ℝ) ≤ Real.log (2 * pk) := by
        refine Real.log_le_log hx_pos ?_
        dsimp only [pk]
        exact_mod_cast hx_le_two
      have hlog_x_pos : 0 < Real.log (x : ℝ) := by
        have h3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (by decide : 3 ≤ 6) hx
        have : Real.exp 1 < (x : ℝ) :=
          lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
        linarith [Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) this]
      have h2pk : Real.log (2 * pk) = Real.log 2 + Real.log pk :=
        Real.log_mul (by norm_num) (by positivity)
      have h1 : Real.log (Real.log (x : ℝ)) - Real.log (Real.log pk) ≤
          Real.log (Real.log 2 + Real.log pk) - Real.log (Real.log pk) := by
        gcongr
        linarith
      have h2 : Real.log (Real.log 2 + Real.log pk) - Real.log (Real.log pk) =
          Real.log (1 + Real.log 2 / Real.log pk) := by
        rw [← Real.log_div (by positivity) hlog_pk_pos.ne']
        congr 1
        field_simp
        ring
      have h3 : Real.log (1 + Real.log 2 / Real.log pk) ≤ Real.log 2 / Real.log pk := by
        have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.log 2 / Real.log pk)
        linarith
      linarith
  have hsub := hmain_part.sub hlog_diff
  rw [sub_zero] at hsub
  refine hsub.congr fun x => by ring

private noncomputable def L (M : ℝ) (x : ℕ) : ℝ := Real.log (Real.log (x : ℝ)) + M

private lemma tendsto_L_atTop (M : ℝ) : Tendsto (L M) atTop atTop :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_add
    tendsto_const_nhds

private noncomputable def r_term (M : ℝ) (n m : ℕ) : ℝ :=
  (F (n / m) : ℝ) / ((n : ℝ) ^ 2 / 2 * L M n)

theorem main_proof : ∀ M : ℝ,
    Tendsto (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) -
      Real.log (Real.log (Nat.nth Nat.Prime k : ℝ))) atTop (nhds M) →
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a329354.a k : ℝ))
      (fun n : ℕ => Real.pi ^ 2 * (n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ)) + M) / 12) := by
  intro M hM
  have hS_sub : Tendsto (fun x : ℕ => S_prime x - L M x) atTop (nhds 0) := by
    have h := (S_prime_sub_log_log_tendsto hM).sub_const M
    rw [sub_self] at h
    refine h.congr fun x => by simp only [L]; ring
  have hL_top : Tendsto (L M) atTop atTop := tendsto_L_atTop M
  have hL_pos : ∀ᶠ x in atTop, 0 < L M x := hL_top.eventually_gt_atTop 0
  have hL_inv : Tendsto (fun x : ℕ => 1 / L M x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hL_top
  have hS_div_L : Tendsto (fun x : ℕ => S_prime x / L M x) atTop (nhds 1) := by
    have hzero : Tendsto (fun x : ℕ => (S_prime x - L M x) / L M x) atTop (nhds 0) :=
      hS_sub.div_atTop hL_top
    have hone := tendsto_const_nhds (x := (1 : ℝ)).add hzero
    rw [add_zero] at hone
    refine hone.congr' ?_
    filter_upwards [hL_pos] with x hxL
    field_simp [hxL.ne']
    ring
  have hF_div : Tendsto (fun x : ℕ => (F x : ℝ) / ((x : ℝ) ^ 2 / 2 * L M x)) atTop (nhds 1) := by
    have hdiff_zero :
        Tendsto (fun x : ℕ => (F x : ℝ) / ((x : ℝ) ^ 2 / 2 * L M x) - S_prime x / L M x)
          atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hL_inv
      filter_upwards [eventually_ge_atTop 1, hL_pos] with x hx1 hxL
      rw [Real.norm_eq_abs]
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
      have hden_pos : (0 : ℝ) < (x : ℝ) ^ 2 / 2 * L M x := by positivity
      have hrewrite : (F x : ℝ) / ((x : ℝ) ^ 2 / 2 * L M x) - S_prime x / L M x =
          ((F x : ℝ) - (x : ℝ) ^ 2 / 2 * S_prime x) / ((x : ℝ) ^ 2 / 2 * L M x) := by
        field_simp [hx_pos.ne', hxL.ne']
      rw [hrewrite, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hxL]
      have hFa := F_approx x
      calc
        |(F x : ℝ) - (x : ℝ) ^ 2 / 2 * S_prime x| * L M x
          ≤ ((x : ℝ) ^ 2 / 2) * L M x := mul_le_mul_of_nonneg_right hFa hxL.le
        _ = 1 * ((x : ℝ) ^ 2 / 2 * L M x) := by ring
    have hsum := hdiff_zero.add hS_div_L
    rw [zero_add] at hsum
    exact hsum.congr fun x => by ring
  have h_unif : ∀ᶠ n in atTop, ∀ m ∈ Finset.Icc 1 n,
      0 ≤ r_term M n m ∧ r_term M n m ≤ 2 / (m : ℝ) ^ 2 := by
    have hS_plus : Tendsto (fun n : ℕ => (S_prime n + 1) / L M n) atTop (nhds 1) := by
      have h := hS_div_L.add hL_inv
      rw [add_zero] at h
      exact h.congr fun n => by ring
    have hle2 : ∀ᶠ n in atTop, (S_prime n + 1) / L M n ≤ 2 :=
      hS_plus.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1, hL_pos, hle2] with n hn1 hxL hle2n m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 2 * L M n := by positivity
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hden_pos.le
    · have hS_mono : S_prime (n / m) ≤ S_prime n := by
        simp only [S_prime]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.div_le_self n m)⟩, hp.2⟩
      have hFa := F_approx (n / m)
      have hF_le : (F (n / m) : ℝ) ≤ ((n / m : ℕ) : ℝ) ^ 2 / 2 * (S_prime (n / m) + 1) := by
        have hab := (abs_le.mp hFa).2
        linarith
      have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        exact_mod_cast Nat.div_mul_le_self n m
      have hF_le2 : (F (n / m) : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ 2 / 2 * (S_prime n + 1) := by
        calc
          (F (n / m) : ℝ) ≤ ((n / m : ℕ) : ℝ) ^ 2 / 2 * (S_prime (n / m) + 1) := hF_le
          _ ≤ ((n : ℝ) / (m : ℝ)) ^ 2 / 2 * (S_prime n + 1) := by
              have hS_nonneg : 0 ≤ S_prime (n / m) :=
                Finset.sum_nonneg fun _ _ => by positivity
              gcongr
      rw [r_term, div_le_div_iff₀ hden_pos (by positivity)]
      calc
        (F (n / m) : ℝ) * (m : ℝ) ^ 2
          ≤ (((n : ℝ) / (m : ℝ)) ^ 2 / 2 * (S_prime n + 1)) * (m : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) ^ 2 / 2 * (S_prime n + 1) := by field_simp [hm_pos.ne']
        _ ≤ (n : ℝ) ^ 2 / 2 * (2 * L M n) := by
            have h1 : S_prime n + 1 ≤ 2 * L M n := (div_le_iff₀ hxL).mp hle2n
            gcongr
        _ = 2 * ((n : ℝ) ^ 2 / 2 * L M n) := by ring
  have h_ptwise : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n : ℕ => r_term M n m) atTop (nhds ((1 : ℝ) / (m : ℝ) ^ 2)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv_top : Tendsto (fun n : ℕ => n / m) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      refine ⟨K * m, fun n hn => ?_⟩
      exact (Nat.le_div_iff_mul_le hm).mpr hn
    have hfactor1 : Tendsto
        (fun n : ℕ => (F (n / m) : ℝ) / (((n / m : ℕ) : ℝ) ^ 2 / 2 * L M (n / m)))
        atTop (nhds 1) := hF_div.comp hdiv_top
    have hfactor2 : Tendsto
        (fun n : ℕ => (((n / m : ℕ) : ℝ) / ((n : ℝ) / (m : ℝ))) ^ 2) atTop (nhds 1) := by
      have hlin : Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / ((n : ℝ) / (m : ℝ)))
          atTop (nhds 1) := by
        have hlow : Tendsto (fun n : ℕ => 1 - (m : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          have := tendsto_const_nhds (x := (1 : ℝ)).sub
            (tendsto_const_nhds (x := (m : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hmod_lt : ((n % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hm)
          have hxr : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.div_add_mod' n m
          have h1 : 1 - (m : ℝ) / (n : ℝ) ≤ ((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) := by
            rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
            linarith
          have h2 : ((n / m : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) = ((n / m : ℕ) : ℝ) / ((n : ℝ) / (m : ℝ)) := by
            field_simp [hn_pos.ne', hm_pos.ne']
          linarith
        · filter_upwards [eventually_ge_atTop 1] with n hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [div_le_one (div_pos hn_pos hm_pos), le_div_iff₀ hm_pos]
          exact_mod_cast Nat.div_mul_le_self n m
      simpa using hlin.pow 2
    have hfactor3 : Tendsto (fun n : ℕ => L M (n / m) / L M n) atTop (nhds 1) := by
      have hlog_n_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hL_diff_bound : ∀ᶠ n : ℕ in atTop,
          |L M (n / m) - L M n| ≤ Real.log 2 := by
        have hev1 : ∀ᶠ n : ℕ in atTop, 2 * Real.log (2 * (m : ℝ)) ≤ Real.log (n : ℝ) :=
          hlog_n_top.eventually_ge_atTop (2 * Real.log (2 * (m : ℝ)))
        have hev2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < Real.log (n : ℝ) :=
          hlog_n_top.eventually_gt_atTop 2
        filter_upwards [eventually_ge_atTop (2 * m), hev1, hev2] with n hnm hlog_ge hlog_gt2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 0 < 2 * m := by omega
          exact_mod_cast lt_of_lt_of_le this hnm
        have hnm_real : (n : ℝ) / (2 * (m : ℝ)) ≤ ((n / m : ℕ) : ℝ) := by
          have hmod : (n : ℝ) = ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod' n m).symm
          have hmod_lt : ((n % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hm)
          have h2m_le_n : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hnm_le_n : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_le_self n m
        have hdiv2m_pos : 0 < (n : ℝ) / (2 * (m : ℝ)) := by positivity
        have hlog_div2m : Real.log ((n : ℝ) / (2 * (m : ℝ))) =
            Real.log (n : ℝ) - Real.log (2 * (m : ℝ)) :=
          Real.log_div hn_pos.ne' (by positivity)
        have hlog_nm_ge : Real.log (n : ℝ) / 2 ≤ Real.log ((n / m : ℕ) : ℝ) := by
          have h1 : Real.log ((n : ℝ) / (2 * (m : ℝ))) ≤ Real.log ((n / m : ℕ) : ℝ) :=
            Real.log_le_log hdiv2m_pos hnm_real
          linarith
        have hlog_nm_pos : 0 < Real.log ((n / m : ℕ) : ℝ) := by linarith
        have hlog_nm_le : Real.log ((n / m : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (lt_of_lt_of_le hdiv2m_pos hnm_real) hnm_le_n
        have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
        have hL_eq : L M (n / m) - L M n =
            Real.log (Real.log ((n / m : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
          simp only [L]; ring
        rw [hL_eq, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hlog_nm_pos hlog_nm_le)),
          neg_sub, ← Real.log_div hlog_n_pos.ne' hlog_nm_pos.ne']
        refine Real.log_le_log (div_pos hlog_n_pos hlog_nm_pos) ?_
        rw [div_le_iff₀ hlog_nm_pos]
        linarith
      have hdiv_zero : Tendsto (fun n : ℕ => (L M (n / m) - L M n) / L M n) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := Real.log 2).div_atTop hL_top)
        filter_upwards [hL_pos, hL_diff_bound] with n hxL hdb
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hxL]
        exact div_le_div_of_nonneg_right hdb hxL.le
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add hdiv_zero)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hL_pos] with n hxL
      field_simp [hxL.ne']
      ring
    have hprod := ((hfactor1.mul hfactor2).mul hfactor3).mul_const ((1 : ℝ) / (m : ℝ) ^ 2)
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    have hnm_pos : ∀ᶠ n in atTop, 0 < n / m := hdiv_top.eventually_gt_atTop 0
    have hL_nm_pos : ∀ᶠ n in atTop, 0 < L M (n / m) := (hL_top.comp hdiv_top).eventually_gt_atTop 0
    filter_upwards [eventually_ge_atTop 1, hL_pos, hnm_pos, hL_nm_pos] with n hn1 hxL hnm hxLnm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnm_rpos : (0 : ℝ) < ((n / m : ℕ) : ℝ) := Nat.cast_pos.mpr hnm
    rw [r_term]
    field_simp [hn_pos.ne', hm_pos.ne', hxL.ne', hnm_rpos.ne', hxLnm.ne']
  have h_sum_tendsto :
      Tendsto (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, r_term M n m)
        atTop (nhds (Real.pi ^ 2 / 6)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hzeta := hasSum_zeta_two
    have htend : Tendsto (fun K : ℕ => ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2)
        atTop (nhds (Real.pi ^ 2 / 6)) := by
      have h0 := hzeta.tendsto_sum_nat
      have hshift : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range (K + 1), (1 : ℝ) / (m : ℝ) ^ 2)
          atTop (nhds (Real.pi ^ 2 / 6)) := h0.comp (tendsto_add_atTop_nat 1)
      refine hshift.congr fun K => ?_
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ K)]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        zero_add]
      congr 1
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) (ε / 4) (by linarith)
    have hK_tail : Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 < ε / 4 := by
      have hdist := hK K le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    have h_head : Tendsto (fun n : ℕ => ∑ m ∈ Finset.Icc 1 K, r_term M n m)
        atTop (nhds (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2)) :=
      tendsto_finsetSum _ fun m hm => h_ptwise m (Finset.mem_Icc.mp hm).1
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp h_head) (ε / 4) (by linarith)
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp h_unif
    refine ⟨max K (max N1 N2), fun n hn => ?_⟩
    have hnK : K ≤ n := le_trans (le_max_left _ _) hn
    have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hsplit_r : ∑ m ∈ Finset.Icc 1 n, r_term M n m =
        ∑ m ∈ Finset.Icc 1 K, r_term M n m + ∑ m ∈ Finset.Icc (K + 1) n, r_term M n m := by
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have htail_r_nonneg : 0 ≤ ∑ m ∈ Finset.Icc (K + 1) n, r_term M n m :=
      Finset.sum_nonneg fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        exact (hN2 n hnN2 m (Finset.mem_Icc.mpr ⟨by omega, hm'.2⟩)).1
    have htail_r_le : ∑ m ∈ Finset.Icc (K + 1) n, r_term M n m ≤
        ∑ m ∈ Finset.Icc (K + 1) n, 2 / (m : ℝ) ^ 2 :=
      Finset.sum_le_sum fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        exact (hN2 n hnN2 m (Finset.mem_Icc.mpr ⟨by omega, hm'.2⟩)).2
    have hsplit_zeta : ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 +
          ∑ m ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 := by
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hn_le_pi : ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
        intro m hm
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
        omega
      calc
        ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Real.pi ^ 2 / 6 := by
            rw [← hzeta.tsum_eq]
            exact hzeta.summable.sum_le_tsum (Finset.range (n + 1)) (fun _ _ => by positivity)
    have htail_zeta_lt : ∑ m ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 < ε / 4 := by
      linarith
    have htail_r_lt : ∑ m ∈ Finset.Icc (K + 1) n, r_term M n m < ε / 2 := by
      have h2 : ∑ m ∈ Finset.Icc (K + 1) n, 2 / (m : ℝ) ^ 2 =
          2 * ∑ m ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith
    have hhead_dist := hN1 n hnN1
    rw [Real.dist_eq] at hhead_dist
    have hK_dist := hK K le_rfl
    rw [Real.dist_eq] at hK_dist
    rw [Real.dist_eq, hsplit_r]
    have heq : ∑ m ∈ Finset.Icc 1 K, r_term M n m + ∑ m ∈ Finset.Icc (K + 1) n, r_term M n m -
        Real.pi ^ 2 / 6 =
        (∑ m ∈ Finset.Icc 1 K, r_term M n m - ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2) +
        (∑ m ∈ Finset.Icc (K + 1) n, r_term M n m +
          (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 - Real.pi ^ 2 / 6)) := by ring
    have htri1 := abs_add_le
      (∑ m ∈ Finset.Icc 1 K, r_term M n m - ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2)
      (∑ m ∈ Finset.Icc (K + 1) n, r_term M n m +
        (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 - Real.pi ^ 2 / 6))
    have htri2 := abs_add_le
      (∑ m ∈ Finset.Icc (K + 1) n, r_term M n m)
      (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 - Real.pi ^ 2 / 6)
    rw [heq]
    rw [abs_of_nonneg htail_r_nonneg] at htri2
    linarith
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hpi2_ne : Real.pi ^ 2 / 6 ≠ 0 := by positivity
    have hdiv := h_sum_tendsto.div_const (Real.pi ^ 2 / 6)
    rw [div_self hpi2_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hL_pos] with n hn1 hxL
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsum_cast : (∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a329354.a k : ℝ)) =
        ∑ m ∈ Finset.Icc 1 n, (F (n / m) : ℝ) := by
      exact_mod_cast sum_a_eq_sum_F n
    dsimp only [Pi.div_apply]
    rw [hsum_cast]
    simp only [r_term, L]
    rw [← Finset.sum_div]
    field_simp [hn_pos.ne', hxL.ne']
    ring
  · filter_upwards [eventually_ge_atTop 1, hL_pos] with n hn1 hxL
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hL_eq : Real.log (Real.log (n : ℝ)) + M = L M n := rfl
    rw [hL_eq]
    positivity

end OMA.P_oeis_a329354

theorem OMA.solution : type_of% @OMA.S_oeis_a329354.main :=
  OMA.P_oeis_a329354.main_proof
