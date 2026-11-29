import OMAStatements.S_oeis_a208060

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Finset Real

namespace OMA.S_oeis_a208060.Proof

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : Real.sqrt x > 0 := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    norm_num
  rw [h1]
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq
  linarith

private lemma summable_term : Summable term := by
  have hpow : Summable (fun j : ℕ => 2 * (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h1).mul_left 2
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hpow
  · unfold term
    apply div_nonneg
    · exact Real.log_nonneg (by norm_cast; omega)
    · positivity
  · unfold term
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hlog : Real.log ((j : ℝ) + 1) ≤ 2 * Real.sqrt ((j : ℝ) + 1) := log_le_two_sqrt hpos
    have hden : ((j : ℝ) + 1) * ((j : ℝ) + 1) ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
      gcongr; linarith
    have hrpow : (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) := by
      push_cast
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hpos
    calc
      Real.log ((j : ℝ) + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2))
          ≤ (2 * Real.sqrt ((j : ℝ) + 1)) / (((j : ℝ) + 1) * ((j : ℝ) + 1)) := by
            exact div_le_div₀ (by positivity) hlog (by positivity) hden
      _ = 2 * (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))⁻¹ := by
            have hsq2 : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) = (j : ℝ) + 1 :=
              Real.mul_self_sqrt hpos.le
            field_simp [hpos.ne', hsq.ne']
            nlinarith [hsq2]

private lemma one_le_div_succ {n j : ℕ} (hj : j < n) : 1 ≤ n / (j + 1) :=
  Nat.div_pos (by omega) (by omega)

private lemma one_le_partialProduct {n m : ℕ} (hm : m ≤ n) : 1 ≤ partialProduct n m := by
  unfold partialProduct
  exact Finset.one_le_prod' fun j hj => one_le_div_succ (by rw [Finset.mem_range] at hj; omega)

private lemma partialProduct_le_self {n m : ℕ} (hm : m ≤ n) :
    partialProduct n m ≤ partialProduct n n := by
  unfold partialProduct
  apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hm)
  intro j hj _
  exact one_le_div_succ (Finset.mem_range.mp hj)

private lemma weighted_bounds (n : ℕ) :
    2 ^ n * partialProduct n n ≤ weighted 2 n ∧
    weighted 2 n ≤ (n + 1) * (2 ^ n * partialProduct n n) := by
  constructor
  · unfold weighted
    exact Finset.single_le_sum (f := fun m => 2 ^ m * partialProduct n m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  · unfold weighted
    calc
      ∑ m ∈ Finset.range (n + 1), 2 ^ m * partialProduct n m
          ≤ ∑ _m ∈ Finset.range (n + 1), 2 ^ n * partialProduct n n := by
            apply Finset.sum_le_sum
            intro m hm
            have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hmn)
              (partialProduct_le_self hmn)
      _ = (n + 1) * (2 ^ n * partialProduct n n) := by
            simp

private lemma filter_div_eq_Ico {n k : ℕ} (hk : 1 ≤ k) :
    (Finset.range n).filter (fun j => n / (j + 1) = k) = Finset.Ico (n / (k + 1)) (n / k) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨_, hdiv⟩
    have h1 : k ≤ n / (j + 1) := by omega
    have h2 : n / (j + 1) < k + 1 := by omega
    rw [Nat.le_div_iff_mul_le (by omega)] at h1
    rw [Nat.div_lt_iff_lt_mul (by omega)] at h2
    have h3 : j + 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have h4 : n / (k + 1) < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
    omega
  · rintro ⟨hlo, hhi⟩
    have hjn : j < n := lt_of_lt_of_le hhi (Nat.div_le_self n k)
    have h3 : (j + 1) * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    have h4 : n < (j + 1) * (k + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
    have h1 : k ≤ n / (j + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have h2 : n / (j + 1) < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
    exact ⟨hjn, by omega⟩

private lemma log_partialProduct_eq_sum (n : ℕ) :
    Real.log (partialProduct n n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n,
        (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ) := by
  have h1 : Real.log (partialProduct n n : ℝ) =
      ∑ j ∈ Finset.range n, Real.log ((n / (j + 1) : ℕ) : ℝ) := by
    unfold partialProduct
    rw [Nat.cast_prod, Real.log_prod]
    intro j hj
    have hpos : 1 ≤ n / (j + 1) := one_le_div_succ (Finset.mem_range.mp hj)
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [h1]
  have hmaps : ∀ j ∈ Finset.range n, n / (j + 1) ∈ Finset.Icc 1 n := by
    intro j hj
    rw [Finset.mem_Icc]
    exact ⟨one_le_div_succ (Finset.mem_range.mp hj), Nat.div_le_self n (j + 1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hconst : ∑ j ∈ (Finset.range n).filter (fun j => n / (j + 1) = k),
      Real.log ((n / (j + 1) : ℕ) : ℝ) =
      ∑ _j ∈ (Finset.range n).filter (fun j => n / (j + 1) = k), Real.log (k : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, filter_div_eq_Ico hk1, Nat.card_Ico]
  have hle : n / (k + 1) ≤ n / k := Nat.div_le_div_left (by omega) (by omega)
  rw [Nat.cast_sub hle]

private lemma sum_by_parts (a b : ℕ → ℝ) (K : ℕ) :
    ∀ n, K + 1 ≤ n →
      ∑ k ∈ Finset.Icc (K + 1) n, (a k - a (k + 1)) * b k + a (n + 1) * b n =
        a (K + 1) * b (K + 1) + ∑ m ∈ Finset.Icc (K + 2) n, a m * (b m - b (m - 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (K + 2) (K + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ m hm ih =>
    have h1 : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc (K + 2) (m + 1) = insert (m + 1) (Finset.Icc (K + 2) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Icc (K + 1) m := by simp
    have hnot2 : m + 1 ∉ Finset.Icc (K + 2) m := by simp
    rw [h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnot2]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    linarith

private lemma sum_inv_sub (K : ℕ) :
    ∀ n, K + 1 ≤ n →
      ∑ m ∈ Finset.Icc (K + 2) n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 / ((K : ℝ) + 1) - 1 / (n : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (K + 2) (K + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    push_cast
    ring
  | succ m hm ih =>
    have h2 : Finset.Icc (K + 2) (m + 1) = insert (m + 1) (Finset.Icc (K + 2) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m + 1 ∉ Finset.Icc (K + 2) m := by simp
    rw [h2, Finset.sum_insert hnot2, ih]
    push_cast
    ring

private lemma nat_div_cast_le (n m : ℕ) (hm : 1 ≤ m) :
    ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  rw [le_div_iff₀ hm0]
  exact_mod_cast Nat.div_mul_le_self n m

private lemma nat_div_cast_gt (n m : ℕ) (hm : 1 ≤ m) :
    (n : ℝ) / (m : ℝ) - 1 < ((n / m : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hlt : n < (n / m + 1) * m := by
    have h1 := Nat.div_add_mod n m
    have h2 := Nat.mod_lt n (by omega : 0 < m)
    nlinarith
  have hltR : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hm0]
  exact hltR

private lemma tail_bound {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    0 ≤ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Ioc K n, (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ) ∧
    (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Ioc K n, (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ) ≤
      (Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1) := by
  have hn1 : 1 ≤ n := le_trans hK hKn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  constructor
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k hk
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hle : n / (k + 1) ≤ n / k := Nat.div_le_div_left (by omega) (by omega)
    have hsub : 0 ≤ ((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ) := by
      have : ((n / (k + 1) : ℕ) : ℝ) ≤ ((n / k : ℕ) : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    exact mul_nonneg hsub hlog
  · by_cases hlt : K + 1 ≤ n
    · have hIoc : Finset.Ioc K n = Finset.Icc (K + 1) n := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc]
      set a : ℕ → ℝ := fun k => ((n / k : ℕ) : ℝ)
      set b : ℕ → ℝ := fun k => Real.log (k : ℝ)
      have han : a (n + 1) = 0 := by
        simp [a, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
      have hsbp := sum_by_parts a b K n hlt
      rw [han, zero_mul, add_zero] at hsbp
      rw [hsbp]
      have hterm1 : a (K + 1) * b (K + 1) ≤ (n : ℝ) * (Real.log ((K : ℝ) + 1) / ((K : ℝ) + 1)) := by
        have ha : a (K + 1) ≤ (n : ℝ) / ((K : ℝ) + 1) := by
          simpa [a] using nat_div_cast_le n (K + 1) (by omega)
        have hb : 0 ≤ b (K + 1) := by
          simp only [b]; push_cast; exact Real.log_nonneg (by linarith)
        have hmul : a (K + 1) * b (K + 1) ≤ ((n : ℝ) / ((K : ℝ) + 1)) * b (K + 1) :=
          mul_le_mul_of_nonneg_right ha hb
        simpa [b, div_mul_eq_mul_div, mul_div_assoc] using hmul
      have hterm2 : ∑ m ∈ Finset.Icc (K + 2) n, a m * (b m - b (m - 1)) ≤
          (n : ℝ) * (1 / ((K : ℝ) + 1)) := by
        have hstep : ∀ m ∈ Finset.Icc (K + 2) n,
            a m * (b m - b (m - 1)) ≤ (n : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
          intro m hm
          have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            linarith
          have ha_le : a m ≤ (n : ℝ) / (m : ℝ) := nat_div_cast_le n m (by omega)
          have ha_nn : 0 ≤ a m := by positivity
          have hb_eq : b m - b (m - 1) = Real.log ((m : ℝ) / ((m : ℝ) - 1)) := by
            simp only [b]
            have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            rw [hcast, Real.log_div hm_pos.ne' hm1_pos.ne']
          have hb_le : b m - b (m - 1) ≤ 1 / ((m : ℝ) - 1) := by
            rw [hb_eq]
            have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
            have heq : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by
              field_simp [hm1_pos.ne']; ring
            linarith
          have hb_nn : 0 ≤ b m - b (m - 1) := by
            rw [hb_eq]
            apply Real.log_nonneg
            rw [one_le_div hm1_pos]
            linarith
          calc
            a m * (b m - b (m - 1)) ≤ ((n : ℝ) / (m : ℝ)) * (1 / ((m : ℝ) - 1)) :=
              mul_le_mul ha_le hb_le hb_nn (by positivity)
            _ = (n : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
              field_simp [hm_pos.ne', hm1_pos.ne']; ring
        calc
          ∑ m ∈ Finset.Icc (K + 2) n, a m * (b m - b (m - 1))
              ≤ ∑ m ∈ Finset.Icc (K + 2) n, (n : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
                Finset.sum_le_sum hstep
          _ = (n : ℝ) * ∑ m ∈ Finset.Icc (K + 2) n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
                rw [← Finset.mul_sum]
          _ = (n : ℝ) * (1 / ((K : ℝ) + 1) - 1 / (n : ℝ)) := by
                rw [sum_inv_sub K n hlt]
          _ ≤ (n : ℝ) * (1 / ((K : ℝ) + 1)) := by
                apply mul_le_mul_of_nonneg_left _ hn0.le
                have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
                linarith
      have htot : a (K + 1) * b (K + 1) + ∑ m ∈ Finset.Icc (K + 2) n, a m * (b m - b (m - 1)) ≤
          (n : ℝ) * ((Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1)) := by
        have hadd : (n : ℝ) * (Real.log ((K : ℝ) + 1) / ((K : ℝ) + 1)) +
            (n : ℝ) * (1 / ((K : ℝ) + 1)) =
            (n : ℝ) * ((Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1)) := by ring
        linarith
      calc
        (1 / (n : ℝ)) * (a (K + 1) * b (K + 1) +
            ∑ m ∈ Finset.Icc (K + 2) n, a m * (b m - b (m - 1)))
            ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
        _ = (Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1) := by
              field_simp [hn0.ne']
    · have hempty : Finset.Ioc K n = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, mul_zero]
      apply div_nonneg _ hK0.le
      have : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith

private lemma sum_Icc_eq_sum_range_term (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      ∑ j ∈ Finset.range K, term j := by
  symm
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ h
    dsimp only at h
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro j _
    unfold term
    push_cast
    ring_nf

private lemma head_bound {n K : ℕ} (hn : 1 ≤ n) :
    |(1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ) -
      ∑ j ∈ Finset.range K, term j| ≤
      (∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)) / (n : ℝ) := by
  rw [← sum_Icc_eq_sum_range_term K]
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Icc 1 K,
        ((1 / (n : ℝ)) * ((((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ)) -
          Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)))|
        ≤ ∑ k ∈ Finset.Icc 1 K,
          |(1 / (n : ℝ)) * ((((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ)) -
            Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (n : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
          have hk1_0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
          have hfrac : 1 / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            field_simp [hk0.ne', hk1_0.ne']; ring
          set x : ℝ := ((n / k : ℕ) : ℝ) / (n : ℝ) - 1 / (k : ℝ)
          set y : ℝ := ((n / (k + 1) : ℕ) : ℝ) / (n : ℝ) - 1 / ((k : ℝ) + 1)
          have hx_le : x ≤ 0 := by
            have := nat_div_cast_le n k hk1
            have : ((n / k : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) / (k : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right this hn0.le
            have heq : ((n : ℝ) / (k : ℝ)) / (n : ℝ) = 1 / (k : ℝ) := by
              field_simp [hn0.ne', hk0.ne']
            linarith
          have hx_gt : -(1 / (n : ℝ)) < x := by
            have := nat_div_cast_gt n k hk1
            have : ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ) < ((n / k : ℕ) : ℝ) / (n : ℝ) :=
              div_lt_div_of_pos_right this hn0
            have heq : ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ) = 1 / (k : ℝ) - 1 / (n : ℝ) := by
              field_simp [hn0.ne', hk0.ne']
            linarith
          have hy_le : y ≤ 0 := by
            have := nat_div_cast_le n (k + 1) (by omega)
            have : ((n / (k + 1) : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) / ((k : ℝ) + 1)) / (n : ℝ) := by
              push_cast at this
              exact div_le_div_of_nonneg_right this hn0.le
            have heq : ((n : ℝ) / ((k : ℝ) + 1)) / (n : ℝ) = 1 / ((k : ℝ) + 1) := by
              field_simp [hn0.ne', hk1_0.ne']
            linarith
          have hy_gt : -(1 / (n : ℝ)) < y := by
            have := nat_div_cast_gt n (k + 1) (by omega)
            have : ((n : ℝ) / ((k : ℝ) + 1) - 1) / (n : ℝ) <
                ((n / (k + 1) : ℕ) : ℝ) / (n : ℝ) := by
              push_cast at this
              exact div_lt_div_of_pos_right this hn0
            have heq : ((n : ℝ) / ((k : ℝ) + 1) - 1) / (n : ℝ) =
                1 / ((k : ℝ) + 1) - 1 / (n : ℝ) := by
              field_simp [hn0.ne', hk1_0.ne']
            linarith
          have hxy : |x - y| ≤ 1 / (n : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          have hfactor :
              (1 / (n : ℝ)) * ((((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ)) -
                Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = (x - y) * Real.log (k : ℝ) := by
            simp only [x, y]
            rw [div_eq_mul_inv (Real.log (k : ℝ)), ← one_div, hfrac]
            ring
          rw [hfactor, abs_mul, abs_of_nonneg hlog]
          calc
            |x - y| * Real.log (k : ℝ) ≤ (1 / (n : ℝ)) * Real.log (k : ℝ) :=
              mul_le_mul_of_nonneg_right hxy hlog
            _ = Real.log (k : ℝ) / (n : ℝ) := by ring
    _ = (∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)) / (n : ℝ) := by
          rw [Finset.sum_div]

private lemma tendsto_log_partialProduct :
    Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (partialProduct n n : ℝ))
      Filter.atTop (nhds (∑' j : ℕ, term j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum_tend := summable_term.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum_tend
  obtain ⟨K0, hK0⟩ := hsum_tend (ε / 3) (by linarith)
  set K : ℕ := max (max K0 1) (Nat.ceil ((9 / ε) ^ 2) + 1)
  have hK1 : 1 ≤ K := le_trans (le_max_right K0 1) (le_max_left _ _)
  have hKK0 : K0 ≤ K := le_trans (le_max_left K0 1) (le_max_left _ _)
  have hP : |∑ j ∈ Finset.range K, term j - ∑' j : ℕ, term j| < ε / 3 := by
    simpa [Real.dist_eq] using hK0 K hKK0
  have hTailEps : (Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1) < ε / 3 := by
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hsqpos : (0 : ℝ) < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr hKpos
    have hlogK : Real.log ((K : ℝ) + 1) ≤ 2 * Real.sqrt ((K : ℝ) + 1) := log_le_two_sqrt hKpos
    have h1sq : (1 : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) hKpos.le]; linarith
    have hbound1 : (Real.log ((K : ℝ) + 1) + 1) / ((K : ℝ) + 1) ≤
        3 / Real.sqrt ((K : ℝ) + 1) := by
      have hnum : Real.log ((K : ℝ) + 1) + 1 ≤ 3 * Real.sqrt ((K : ℝ) + 1) := by linarith
      have hsq2 : Real.sqrt ((K : ℝ) + 1) * Real.sqrt ((K : ℝ) + 1) = (K : ℝ) + 1 :=
        Real.mul_self_sqrt hKpos.le
      rw [div_le_div_iff₀ hKpos hsqpos]
      nlinarith
    have hKbig : (9 / ε) ^ 2 < (K : ℝ) + 1 := by
      have hceil : (9 / ε) ^ 2 ≤ (Nat.ceil ((9 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hleK : Nat.ceil ((9 / ε) ^ 2) + 1 ≤ K := le_max_right _ _
      have hleKR : (Nat.ceil ((9 / ε) ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hleK
      linarith
    have hsqbig : 9 / ε < Real.sqrt ((K : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 9 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hKbig
    have hbound2 : 3 / Real.sqrt ((K : ℝ) + 1) < ε / 3 := by
      rw [div_lt_div_iff₀ hsqpos (by norm_num : (0 : ℝ) < 3)]
      have : 9 < ε * Real.sqrt ((K : ℝ) + 1) := by
        have := (div_lt_iff₀ hε).mp hsqbig
        linarith
      linarith
    linarith
  set C : ℝ := ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)
  have hCnn : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro k hk
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
  refine ⟨max K (Nat.ceil (3 * C / ε) + 1), ?_⟩
  intro n hn
  have hKn : K ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans hK1 hKn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.dist_eq, log_partialProduct_eq_sum n]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Ioc K n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := (Finset.mem_Icc.mp hx1).2
    have := (Finset.mem_Ioc.mp hx2).1
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hHead := head_bound (n := n) (K := K) hn1
  have hTail := tail_bound hK1 hKn
  have hHeadEps : C / (n : ℝ) < ε / 3 := by
    have hceil : 3 * C / ε ≤ (Nat.ceil (3 * C / ε) : ℝ) := Nat.le_ceil _
    have hlen : Nat.ceil (3 * C / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hlenR : (Nat.ceil (3 * C / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlen
    have hgt : 3 * C / ε < (n : ℝ) := by linarith
    rw [div_lt_iff₀ hε] at hgt
    rw [div_lt_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hHeadLt :
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ) -
        ∑ j ∈ Finset.range K, term j| < ε / 3 := lt_of_le_of_lt hHead hHeadEps
  have hTailAbs :
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc K n,
          (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ)| < ε / 3 := by
    rw [abs_of_nonneg hTail.1]
    exact lt_of_le_of_lt hTail.2 hTailEps
  set H := (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
      (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ)
  set T := (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc K n,
      (((n / k : ℕ) : ℝ) - ((n / (k + 1) : ℕ) : ℝ)) * Real.log (k : ℝ)
  set P := ∑ j ∈ Finset.range K, term j
  set L := ∑' j : ℕ, term j
  have htri : |H + T - L| ≤ |H - P| + |T| + |P - L| := by
    have heq : H + T - L = (H - P) + T + (P - L) := by ring
    rw [heq]
    linarith [abs_add_le (H - P + T) (P - L), abs_add_le (H - P) T]
  linarith

private lemma tendsto_log_succ_div :
    Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ((n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (Nat.ceil ((4 / ε) ^ 2) + 1), ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq0 : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · have hlog : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) :=
      log_le_two_sqrt (by positivity)
    have hle2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      calc
        Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hbound : (1 / (n : ℝ)) * Real.log ((n : ℝ) + 1) ≤ 4 / Real.sqrt (n : ℝ) := by
      have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
      have hnum : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
      rw [one_div_mul_eq_div, div_le_div_iff₀ hn0 hsq0]
      nlinarith
    have hnbig : (4 / ε) ^ 2 < (n : ℝ) := by
      have hceil : (4 / ε) ^ 2 ≤ (Nat.ceil ((4 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hlen : Nat.ceil ((4 / ε) ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hlenR : (Nat.ceil ((4 / ε) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlen
      linarith
    have hsqbig : 4 / ε < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hnbig
    have hlt : 4 / Real.sqrt (n : ℝ) < ε := by
      rw [div_lt_iff₀ hsq0]
      have := (div_lt_iff₀ hε).mp hsqbig
      linarith
    linarith
  · apply mul_nonneg (by positivity)
    exact Real.log_nonneg (by linarith)

private lemma tendsto_weighted :
    Filter.Tendsto (fun n : ℕ => (weighted 2 n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (2 * luroth)) := by
  have hlog_w : Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (weighted 2 n : ℝ))
      Filter.atTop (nhds (Real.log 2 + ∑' j : ℕ, term j)) := by
    have hlo : Filter.Tendsto
        (fun n : ℕ => Real.log 2 + (1 / (n : ℝ)) * Real.log (partialProduct n n : ℝ))
        Filter.atTop (nhds (Real.log 2 + ∑' j : ℕ, term j)) :=
      tendsto_const_nhds.add tendsto_log_partialProduct
    have hhi : Filter.Tendsto
        (fun n : ℕ => Real.log 2 + (1 / (n : ℝ)) * Real.log ((n : ℝ) + 1) +
          (1 / (n : ℝ)) * Real.log (partialProduct n n : ℝ))
        Filter.atTop (nhds (Real.log 2 + ∑' j : ℕ, term j)) := by
      simpa [add_zero] using (tendsto_const_nhds.add tendsto_log_succ_div).add tendsto_log_partialProduct
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hpp_pos : (0 : ℝ) < (partialProduct n n : ℝ) := by
        exact_mod_cast (one_le_partialProduct (le_refl n))
      have hbase_pos : (0 : ℝ) < ((2 ^ n * partialProduct n n : ℕ) : ℝ) := by
        push_cast; positivity
      have hw_ge : ((2 ^ n * partialProduct n n : ℕ) : ℝ) ≤ (weighted 2 n : ℝ) :=
        Nat.cast_le.mpr (weighted_bounds n).1
      have hlog_le : Real.log ((2 ^ n * partialProduct n n : ℕ) : ℝ) ≤
          Real.log (weighted 2 n : ℝ) := Real.log_le_log hbase_pos hw_ge
      have hlog_eq : Real.log ((2 ^ n * partialProduct n n : ℕ) : ℝ) =
          (n : ℝ) * Real.log 2 + Real.log (partialProduct n n : ℝ) := by
        push_cast
        rw [Real.log_mul (by positivity) hpp_pos.ne', Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [hlog_eq] at hmul
      have hsimp : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2 + Real.log (partialProduct n n : ℝ)) =
          Real.log 2 + (1 / (n : ℝ)) * Real.log (partialProduct n n : ℝ) := by
        field_simp [hn0.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hpp_pos : (0 : ℝ) < (partialProduct n n : ℝ) := by
        exact_mod_cast (one_le_partialProduct (le_refl n))
      have hbase_pos : (0 : ℝ) < ((2 ^ n * partialProduct n n : ℕ) : ℝ) := by
        push_cast; positivity
      have hw_pos : (0 : ℝ) < (weighted 2 n : ℝ) :=
        lt_of_lt_of_le hbase_pos (Nat.cast_le.mpr (weighted_bounds n).1)
      have hw_le : (weighted 2 n : ℝ) ≤
          (((n + 1) * (2 ^ n * partialProduct n n) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (weighted_bounds n).2
      have hlog_le : Real.log (weighted 2 n : ℝ) ≤
          Real.log (((n + 1) * (2 ^ n * partialProduct n n) : ℕ) : ℝ) :=
        Real.log_le_log hw_pos hw_le
      have hlog_eq : Real.log (((n + 1) * (2 ^ n * partialProduct n n) : ℕ) : ℝ) =
          Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log 2 + Real.log (partialProduct n n : ℝ) := by
        push_cast
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hpp_pos.ne', Real.log_pow]
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [hlog_eq] at hmul
      have hsimp : (1 / (n : ℝ)) *
          (Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log 2 + Real.log (partialProduct n n : ℝ)) =
          Real.log 2 + (1 / (n : ℝ)) * Real.log ((n : ℝ) + 1) +
            (1 / (n : ℝ)) * Real.log (partialProduct n n : ℝ) := by
        field_simp [hn0.ne']; ring
      linarith
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp ((1 / (n : ℝ)) * Real.log (weighted 2 n : ℝ)))
      Filter.atTop (nhds (2 * luroth)) := by
    have htarget : Real.exp (Real.log 2 + ∑' j : ℕ, term j) = 2 * luroth := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rfl
    rw [← htarget]
    exact (Real.continuous_exp.tendsto _).comp hlog_w
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpp_pos : (0 : ℝ) < (partialProduct n n : ℝ) := by
    exact_mod_cast (one_le_partialProduct (le_refl n))
  have hw_pos : (0 : ℝ) < (weighted 2 n : ℝ) := by
    have hbase : (0 : ℝ) < ((2 ^ n * partialProduct n n : ℕ) : ℝ) := by push_cast; positivity
    exact lt_of_lt_of_le hbase (Nat.cast_le.mpr (weighted_bounds n).1)
  rw [Real.rpow_def_of_pos hw_pos, mul_comm]

end OMA.S_oeis_a208060.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a208060.main :=
  ⟨OMA.S_oeis_a208060.Proof.summable_term, OMA.S_oeis_a208060.Proof.tendsto_weighted⟩
