import OMAStatements.S_oeis_a361132

namespace OMA.S_oeis_a361132_Proof

open Real Filter Topology
open OMA.S_oeis_a361132 (c)

private lemma pow_three_le_three_pow (j : ℕ) : j ^ 3 ≤ 3 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
    · decide
    · decide
    · decide
    · have ha : 3 * j ^ 2 ≤ j ^ 3 := by nlinarith
      have hb : 3 * j + 1 ≤ j ^ 3 := by nlinarith
      have h1 : (j + 1) ^ 3 ≤ 3 * j ^ 3 := by
        have hexp : (j + 1) ^ 3 = j ^ 3 + 3 * j ^ 2 + (3 * j + 1) := by ring
        omega
      calc (j + 1) ^ 3 ≤ 3 * j ^ 3 := h1
        _ ≤ 3 * 3 ^ j := by gcongr
        _ = 3 ^ (j + 1) := by ring

private lemma nat_pow_le_pow_ceil_third (j k : ℕ) : j ^ k ≤ (3 ^ (k / 3 + 1)) ^ j := by
  have hk : k ≤ 3 * (k / 3 + 1) := by omega
  have hpow : (j ^ k) ^ 3 ≤ ((3 ^ (k / 3 + 1)) ^ j) ^ 3 := by
    calc (j ^ k) ^ 3 = (j ^ 3) ^ k := by ring
      _ ≤ (3 ^ j) ^ k := Nat.pow_le_pow_left (pow_three_le_three_pow j) k
      _ = (3 ^ k) ^ j := by ring
      _ ≤ (3 ^ (3 * (k / 3 + 1))) ^ j :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hk) j
      _ = (3 ^ ((k / 3 + 1) * 3)) ^ j := by rw [mul_comm 3]
      _ = ((3 ^ (k / 3 + 1)) ^ 3) ^ j := by rw [pow_mul]
      _ = (3 ^ (k / 3 + 1)) ^ (3 * j) := by rw [← pow_mul]
      _ = (3 ^ (k / 3 + 1)) ^ (j * 3) := by rw [mul_comm 3 j]
      _ = ((3 ^ (k / 3 + 1)) ^ j) ^ 3 := by rw [pow_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow

private lemma factorial_le_succ_pow (k : ℕ) : Nat.factorial k ≤ (k + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    calc (k + 1) * Nat.factorial k ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1 + 1) * (k + 1 + 1) ^ k := by gcongr <;> omega
      _ = (k + 1 + 1) ^ (k + 1) := by ring

private lemma exp_quarter_lt_three_halves : exp (1 / 4 : ℝ) < 3 / 2 := by
  have h1 : exp (1 / 4 : ℝ) ^ 4 = exp 1 := by
    rw [← exp_nat_mul]
    norm_num
  have h2 : exp 1 < (3 / 2 : ℝ) ^ 4 := by
    have := exp_one_lt_d9
    linarith
  rw [← h1] at h2
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h2

private lemma term_le_exp_bound (k j : ℕ) :
    ((j + 1 : ℝ) ^ k) ≤ ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 2 : ℝ) ^ (j + 1) := by
  have hy : (0 : ℝ) ≤ (j + 1 : ℝ) / 4 := by positivity
  have hexp := pow_div_factorial_le_exp ((j + 1 : ℝ) / 4) hy k
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have h1 : ((j + 1 : ℝ) / 4) ^ k ≤ (Nat.factorial k : ℝ) * exp ((j + 1 : ℝ) / 4) := by
    rwa [div_le_iff₀ hfac, mul_comm] at hexp
  have h2 : exp ((j + 1 : ℝ) / 4) = exp (1 / 4 : ℝ) ^ (j + 1) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : exp (1 / 4 : ℝ) ^ (j + 1) ≤ (3 / 2 : ℝ) ^ (j + 1) := by
    gcongr
    exact exp_quarter_lt_three_halves.le
  calc ((j + 1 : ℝ) ^ k) = (4 : ℝ) ^ k * ((j + 1 : ℝ) / 4) ^ k := by
        rw [div_pow, ← mul_div_assoc, mul_comm ((4 : ℝ) ^ k), mul_div_cancel_right₀]
        positivity
    _ ≤ (4 : ℝ) ^ k * ((Nat.factorial k : ℝ) * exp ((j + 1 : ℝ) / 4)) := by gcongr
    _ = ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * exp (1 / 4 : ℝ) ^ (j + 1) := by rw [h2]; ring
    _ ≤ ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 2 : ℝ) ^ (j + 1) := by gcongr

private lemma summable_li_term (k : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    Summable (fun j : ℕ => ((j + 1 : ℝ) ^ k) / (p ^ (j + 1))) := by
  have hq : (3 / 2 : ℝ) / p < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hgeom : Summable (fun j : ℕ =>
      ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * ((3 / 2 : ℝ) / p) ^ (j + 1)) := by
    have hs := summable_geometric_of_lt_one (by positivity) hq
    have hs1 : Summable (fun j : ℕ => ((3 / 2 : ℝ) / p) * ((3 / 2 : ℝ) / p) ^ j) :=
      hs.mul_left _
    have hs2 : Summable (fun j : ℕ =>
        ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (((3 / 2 : ℝ) / p) * ((3 / 2 : ℝ) / p) ^ j)) :=
      hs1.mul_left _
    refine hs2.congr fun j => ?_
    rw [pow_succ']
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hgeom
  rw [div_pow, mul_div_assoc']
  refine div_le_div_of_nonneg_right (term_le_exp_bound k j) (by positivity)

private lemma li_le_two (k : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (∑' j : ℕ, ((j + 1 : ℝ) ^ k) / (p ^ (j + 1))) ≤ 3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
  have hsum := summable_li_term k hp
  have hgeom : Summable (fun j : ℕ =>
      ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 4 : ℝ) ^ (j + 1)) := by
    have hs := summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
    exact ((hs.mul_left (3 / 4 : ℝ)).mul_left ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))).congr fun j => by
      rw [pow_succ']
  have hle : (∑' j : ℕ, ((j + 1 : ℝ) ^ k) / (p ^ (j + 1))) ≤
      ∑' j : ℕ, ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 4 : ℝ) ^ (j + 1) := by
    refine hsum.tsum_le_tsum (fun j => ?_) hgeom
    calc ((j + 1 : ℝ) ^ k) / (p ^ (j + 1))
        ≤ ((j + 1 : ℝ) ^ k) / ((2 : ℝ) ^ (j + 1)) := by gcongr
      _ ≤ (((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 2 : ℝ) ^ (j + 1)) / ((2 : ℝ) ^ (j + 1)) := by
          gcongr
          exact term_le_exp_bound k j
      _ = ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 4 : ℝ) ^ (j + 1) := by
          rw [mul_div_assoc, ← div_pow]
          norm_num
  have hval : (∑' j : ℕ, ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 4 : ℝ) ^ (j + 1)) =
      3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
    have : (fun j : ℕ => ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 4 : ℝ) ^ (j + 1)) =
        (fun j : ℕ => ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ j) := by
      ext j
      rw [pow_succ']
      ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith

private lemma tail_le_inv_sq (k : ℕ) {p : ℝ} (hp : 3 ≤ p) :
    (∑' j : ℕ, ((j + 2 : ℝ) ^ k) / (p ^ (j + 2))) ≤
      (9 / 2 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))) / p ^ 2 := by
  have hp2 : 2 ≤ p := by linarith
  have hsum_tail : Summable (fun j : ℕ => ((j + 2 : ℝ) ^ k) / (p ^ (j + 2))) := by
    refine ((summable_li_term k hp2).comp_injective Nat.succ_injective).congr fun j => ?_
    dsimp
    push_cast
    ring_nf
  have hq : (3 / 2 : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hgeom : Summable (fun j : ℕ =>
      ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * ((3 / 2 : ℝ) / p) ^ (j + 2)) := by
    have hs := summable_geometric_of_lt_one (by positivity) (by linarith : (3 / 2 : ℝ) / p < 1)
    exact ((hs.mul_left (((3 / 2 : ℝ) / p) ^ 2)).mul_left
      ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))).congr fun j => by
      rw [pow_add]
      ring
  have hle : (∑' j : ℕ, ((j + 2 : ℝ) ^ k) / (p ^ (j + 2))) ≤
      ∑' j : ℕ, ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * ((3 / 2 : ℝ) / p) ^ (j + 2) := by
    refine hsum_tail.tsum_le_tsum (fun j => ?_) hgeom
    have htb' : ((j + 2 : ℝ) ^ k) ≤ ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 2 : ℝ) ^ (j + 2) := by
      have h := term_le_exp_bound k (j + 1)
      rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j + 2 : ℝ) by push_cast; ring] at h
      exact h
    calc ((j + 2 : ℝ) ^ k) / (p ^ (j + 2))
        ≤ (((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (3 / 2 : ℝ) ^ (j + 2)) / (p ^ (j + 2)) := by
          gcongr
      _ = ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * ((3 / 2 : ℝ) / p) ^ (j + 2) := by
          rw [mul_div_assoc, ← div_pow]
  have hval : (∑' j : ℕ, ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * ((3 / 2 : ℝ) / p) ^ (j + 2)) =
      ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (((3 / 2 : ℝ) / p) ^ 2 * (1 - (3 / 2 : ℝ) / p)⁻¹) := by
    have : (fun j : ℕ => ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * ((3 / 2 : ℝ) / p) ^ (j + 2)) =
        (fun j : ℕ =>
          ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) * ((3 / 2 : ℝ) / p) ^ 2) * ((3 / 2 : ℝ) / p) ^ j) := by
      ext j
      rw [pow_add]
      ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    ring
  have hinv : (1 - (3 / 2 : ℝ) / p)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hval2 : ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
        (((3 / 2 : ℝ) / p) ^ 2 * (1 - (3 / 2 : ℝ) / p)⁻¹) ≤
      (9 / 2 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))) / p ^ 2 := by
    calc ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (((3 / 2 : ℝ) / p) ^ 2 * (1 - (3 / 2 : ℝ) / p)⁻¹)
        ≤ ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (((3 / 2 : ℝ) / p) ^ 2 * 2) := by gcongr
      _ = (9 / 2 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))) / p ^ 2 := by ring
  linarith

private noncomputable def factor (k : ℕ) (p : Nat.Primes) : ℝ :=
  (1 + ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1))) * (1 - 1 / (p : ℝ))

private lemma one_le_factor {k : ℕ} (hk : 1 ≤ k) (p : Nat.Primes) : 1 ≤ factor k p := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hsum := summable_li_term k hp
  have hsum_tail : Summable (fun j : ℕ => ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2))) := by
    refine (hsum.comp_injective Nat.succ_injective).congr fun j => ?_
    dsimp
    push_cast
    ring_nf
  have hL : (∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1))) =
      1 / (p : ℝ) + ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
    rw [hsum.tsum_eq_zero_add]
    have htail_eq : (∑' b : ℕ, (((b + 1 : ℕ) : ℝ) + 1) ^ k / (p : ℝ) ^ (b + 1 + 1)) =
        ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
      congr 1
      ext b
      push_cast
      ring_nf
    rw [htail_eq]
    norm_num
  have htail_ge : (2 : ℝ) / (p : ℝ) ^ 2 ≤ ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
    have h0 := hsum_tail.le_tsum 0 (fun j _ => by positivity)
    norm_num at h0
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      exact_mod_cast this
    calc (2 : ℝ) / (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ k / (p : ℝ) ^ 2 := by gcongr
      _ ≤ ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := h0
  have hL_ge : 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ≤
      ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) := by linarith
  have hcalc : 1 ≤ (1 + (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)) * (1 - 1 / (p : ℝ)) := by
    have h1 : (1 + (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)) * (1 - 1 / (p : ℝ)) - 1 =
        ((p : ℝ) - 2) / (p : ℝ) ^ 3 := by
      field_simp
      ring
    have h2 : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 3 := div_nonneg (by linarith) (by positivity)
    linarith
  have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hmul : (1 + (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)) * (1 - 1 / (p : ℝ)) ≤ factor k p := by
    unfold factor
    gcongr
  linarith

private lemma log_factor_le_tail (k : ℕ) (p : Nat.Primes) :
    log (factor k p) ≤ ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hsum := summable_li_term k hp
  have hL : (∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1))) =
      1 / (p : ℝ) + ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
    rw [hsum.tsum_eq_zero_add]
    have htail_eq : (∑' b : ℕ, (((b + 1 : ℕ) : ℝ) + 1) ^ k / (p : ℝ) ^ (b + 1 + 1)) =
        ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
      congr 1
      ext b
      push_cast
      ring_nf
    rw [htail_eq]
    norm_num
  have hpos : 0 < factor k p := by
    unfold factor
    have hli : 0 ≤ ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) :=
      tsum_nonneg fun j => by positivity
    have h1p : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    positivity
  have hle : factor k p ≤ 1 + ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
    unfold factor
    rw [hL]
    set R := ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2))
    have hR : 0 ≤ R := tsum_nonneg fun j => by positivity
    have h1p : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
    calc (1 + (1 / (p : ℝ) + R)) * (1 - 1 / (p : ℝ))
        = 1 - 1 / (p : ℝ) ^ 2 + R * (1 - 1 / (p : ℝ)) := by ring
      _ ≤ 1 + R * 1 := by
          have hsq : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
          have hRmul : R * (1 - 1 / (p : ℝ)) ≤ R * 1 := mul_le_mul_of_nonneg_left h1p hR
          linarith
      _ = 1 + R := by ring
  linarith [log_le_sub_one_of_pos hpos]

private lemma summable_log_factor {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : Nat.Primes => log (factor k p)) := by
  let M : ℝ := max (12 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)))
    (9 / 2 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)))
  have hsum_sq : Summable (fun p : Nat.Primes => M / (p : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hp : Summable (fun p : Nat.Primes => 1 / (p : ℝ) ^ 2) :=
      hnat.comp_injective Subtype.coe_injective
    refine (hp.mul_left M).congr fun p => ?_
    ring
  refine Summable.of_nonneg_of_le (fun p => log_nonneg (one_le_factor hk p)) (fun p => ?_) hsum_sq
  have hlog := log_factor_le_tail k p
  by_cases hp3 : 3 ≤ (p : ℕ)
  · have ht := tail_le_inv_sq k (by exact_mod_cast hp3 : (3 : ℝ) ≤ (p : ℝ))
    have hM : 9 / 2 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) ≤ M := le_max_right _ _
    calc log (factor k p) ≤ ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := hlog
      _ ≤ (9 / 2 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))) / (p : ℝ) ^ 2 := ht
      _ ≤ M / (p : ℝ) ^ 2 := by gcongr
  · have hp2 : (p : ℕ) = 2 := by
      have := p.prop.two_le
      omega
    have hL := li_le_two k (by exact_mod_cast p.prop.two_le : (2 : ℝ) ≤ (p : ℝ))
    have hsum := summable_li_term k (by exact_mod_cast p.prop.two_le : (2 : ℝ) ≤ (p : ℝ))
    have ht_le : (∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2))) ≤
        ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) := by
      rw [hsum.tsum_eq_zero_add]
      have h0 : 0 ≤ ((0 + 1 : ℝ) ^ k) / ((p : ℝ) ^ (0 + 1)) := by positivity
      have htail_eq : (∑' b : ℕ, (((b + 1 : ℕ) : ℝ) + 1) ^ k / (p : ℝ) ^ (b + 1 + 1)) =
          ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := by
        congr 1
        ext b
        push_cast
        ring_nf
      rw [htail_eq]
      linarith
    have hM : 12 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) ≤ M := le_max_left _ _
    have hp_val : (p : ℝ) = 2 := by exact_mod_cast hp2
    calc log (factor k p) ≤ ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p : ℝ) ^ (j + 2)) := hlog
      _ ≤ ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) := ht_le
      _ ≤ 3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := hL
      _ = (12 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))) / (p : ℝ) ^ 2 := by rw [hp_val]; ring
      _ ≤ M / (p : ℝ) ^ 2 := by gcongr

private lemma log_c_eq_tsum {k : ℕ} (hk : 1 ≤ k) :
    log (c k) = ∑' p : Nat.Primes, log (factor k p) := by
  have hpos : ∀ p : Nat.Primes, 0 < factor k p := fun p => by linarith [one_le_factor hk p]
  have hprod : exp (∑' p : Nat.Primes, log (factor k p)) = c k :=
    rexp_tsum_eq_tprod hpos (summable_log_factor hk)
  rw [← hprod, log_exp]

private lemma tsum_inv_sq_shift_le (P : ℕ) (hP : 1 ≤ P) :
    (∑' m : ℕ, 1 / ((P + 1 + m : ℝ) ^ 2)) ≤ 1 / (P : ℝ) := by
  have hsum : Summable (fun m : ℕ => 1 / ((P + 1 + m : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine (hnat.comp_injective (fun a b (h : P + 1 + a = P + 1 + b) => by omega)).congr fun m => ?_
    dsimp
    push_cast
    ring_nf
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  have hle : ∀ m : ℕ, 1 / ((P + 1 + m : ℝ) ^ 2) ≤ 1 / (P + m : ℝ) - 1 / (P + (m + 1) : ℝ) := by
    intro m
    have hPm : (0 : ℝ) < P + m := by positivity
    have hPm1 : (0 : ℝ) < P + (m + 1 : ℕ) := by positivity
    have hsub : 1 / (P + m : ℝ) - 1 / (P + (m + 1 : ℕ) : ℝ) =
        1 / ((P + m : ℝ) * (P + (m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    push_cast at hsub ⊢
    rw [hsub]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  calc ∑ m ∈ Finset.range N, 1 / ((P + 1 + m : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.range N, (1 / (P + m : ℝ) - 1 / (P + (m + 1) : ℝ)) :=
        Finset.sum_le_sum fun m _ => hle m
    _ = 1 / (P + (0 : ℕ) : ℝ) - 1 / (P + (N : ℕ) : ℝ) := by
        simpa using Finset.sum_range_sub' (fun m => 1 / (P + m : ℝ)) N
    _ ≤ 1 / (P : ℝ) := by
        have : 0 ≤ 1 / (P + (N : ℕ) : ℝ) := by positivity
        simp only [Nat.cast_zero, add_zero]
        linarith

private lemma log_c_upper {k : ℕ} (hk : 1 ≤ k) :
    log (c k) ≤ (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
        ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) +
      (3 ^ (k / 3 + 1) : ℝ) := by
  rw [log_c_eq_tsum hk]
  let Q : ℕ := 3 ^ (k / 3 + 1)
  let P : ℕ := 2 * Q
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow _ _ (by norm_num)
  have hP_pos : 1 ≤ P := by omega
  let S : Finset Nat.Primes := (Finset.range (P + 1)).subtype Nat.Prime
  have hsplit := (summable_log_factor hk).sum_add_tsum_compl (s := S)
  rw [← hsplit]
  have hS_bound : ∑ p ∈ S, log (factor k p) ≤
      ((P : ℝ) + 1) * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) := by
    have hterm : ∀ p ∈ S, log (factor k p) ≤
        (k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) := by
      intro p _
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hf_le : factor k p ≤ 1 + 3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
        unfold factor
        have h1p : 1 - 1 / (p : ℝ) ≤ 1 := by
          have : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith
        have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
          rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        have hli := li_le_two k hp2
        have hli_nonneg : 0 ≤ ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) :=
          tsum_nonneg fun j => by positivity
        calc (1 + ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1))) * (1 - 1 / (p : ℝ))
            ≤ (1 + 3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ))) * 1 := by gcongr
          _ = 1 + 3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by ring
      have hfac_le : (Nat.factorial k : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
        exact_mod_cast factorial_le_succ_pow k
      have hpow_ge : (1 : ℝ) ≤ (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ k := by
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k :=
          one_le_pow₀ (by linarith [show (0 : ℝ) ≤ k by positivity])
        nlinarith
      have hf_le2 : factor k p ≤ (4 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ k := by
        calc factor k p ≤ 1 + 3 * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) := hf_le
          _ ≤ (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ k + 3 * ((4 : ℝ) ^ k * ((k : ℝ) + 1) ^ k) := by
              gcongr
          _ = (4 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ k := by rw [pow_succ]; ring
      have hf_pos : 0 < factor k p := by linarith [one_le_factor hk p]
      calc log (factor k p) ≤ log ((4 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ k) :=
            log_le_log hf_pos hf_le2
        _ = log ((4 : ℝ) ^ (k + 1)) + log (((k : ℝ) + 1) ^ k) := by
            rw [log_mul (by positivity) (by positivity)]
        _ = (k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) := by
            rw [log_pow, log_pow]
            push_cast
            ring
    have hcard : S.card ≤ P + 1 := by
      have himg : S.card ≤ (Finset.range (P + 1)).card :=
        Finset.card_le_card_of_injOn (fun p : Nat.Primes => (p : ℕ))
          (fun p hp => Finset.mem_subtype.mp hp)
          (fun a _ b _ h => Subtype.ext h)
      exact himg.trans (by rw [Finset.card_range])
    calc ∑ p ∈ S, log (factor k p)
        ≤ ∑ _p ∈ S, ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P : ℝ) + 1) * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) := by
          have hnonneg : 0 ≤ (k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) := by
            have h1 : 0 ≤ log 4 := log_nonneg (by norm_num)
            have h2 : 0 ≤ log ((k : ℝ) + 1) :=
              log_nonneg (by linarith [show (0 : ℝ) ≤ k by positivity])
            positivity
          gcongr
          exact_mod_cast hcard
  have htail_bound : (∑' p : ↑(S : Set Nat.Primes)ᶜ, log (factor k p)) ≤ (Q : ℝ) := by
    have hgt_of_compl : ∀ p : ↑(S : Set Nat.Primes)ᶜ, P + 1 ≤ (p.1 : ℕ) := by
      intro p
      have hnot : p.1 ∉ S := p.2
      by_contra hlt
      exact hnot (Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega)))
    have hterm_tail : ∀ p : ↑(S : Set Nat.Primes)ᶜ,
        log (factor k p.1) ≤ 2 * (Q : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2) := by
      intro p
      have hp_gt : P + 1 ≤ (p.1 : ℕ) := hgt_of_compl p
      have hp_ge : (P : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : P ≤ (p.1 : ℕ))
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.1.prop.two_le
      have hsum_tail : Summable (fun j : ℕ => ((j + 2 : ℝ) ^ k) / ((p.1 : ℝ) ^ (j + 2))) := by
        refine ((summable_li_term k hp2).comp_injective Nat.succ_injective).congr fun j => ?_
        dsimp
        push_cast
        ring_nf
      have hgeom : Summable (fun j : ℕ => ((Q : ℝ) ^ 2 / (p.1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle_j : ∀ j : ℕ, ((j + 2 : ℝ) ^ k) / ((p.1 : ℝ) ^ (j + 2)) ≤
          ((Q : ℝ) ^ 2 / (p.1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j := by
        intro j
        have hjk : ((j + 2 : ℝ) ^ k) ≤ (Q : ℝ) ^ (j + 2) := by
          exact_mod_cast nat_pow_le_pow_ceil_third (j + 2) k
        have hpj : (2 * (Q : ℝ)) ^ j ≤ (p.1 : ℝ) ^ j := by
          have : (P : ℝ) ^ j ≤ (p.1 : ℝ) ^ j := by gcongr
          simpa [P, Nat.cast_mul] using this
        have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
        have hQ_pos' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
        calc ((j + 2 : ℝ) ^ k) / ((p.1 : ℝ) ^ (j + 2))
            ≤ (Q : ℝ) ^ (j + 2) / ((p.1 : ℝ) ^ 2 * (p.1 : ℝ) ^ j) := by
              rw [show (p.1 : ℝ) ^ (j + 2) = (p.1 : ℝ) ^ 2 * (p.1 : ℝ) ^ j by ring]
              gcongr
          _ ≤ (Q : ℝ) ^ (j + 2) / ((p.1 : ℝ) ^ 2 * (2 * (Q : ℝ)) ^ j) := by
              gcongr
          _ = ((Q : ℝ) ^ 2 / (p.1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j := by
              rw [pow_add, mul_pow, one_div_pow]
              field_simp
      calc log (factor k p.1)
          ≤ ∑' j : ℕ, ((j + 2 : ℝ) ^ k) / ((p.1 : ℝ) ^ (j + 2)) := log_factor_le_tail k p.1
        _ ≤ ∑' j : ℕ, ((Q : ℝ) ^ 2 / (p.1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j :=
            hsum_tail.tsum_le_tsum hle_j hgeom
        _ = ((Q : ℝ) ^ 2 / (p.1 : ℝ) ^ 2) * 2 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
        _ = 2 * (Q : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2) := by ring
    have hsum_comp : Summable (fun p : ↑(S : Set Nat.Primes)ᶜ => log (factor k p.1)) :=
      (summable_log_factor hk).subtype _
    have hsum_rhs : Summable (fun p : ↑(S : Set Nat.Primes)ᶜ => 2 * (Q : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2)) := by
      have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have hsub : Summable (fun p : ↑(S : Set Nat.Primes)ᶜ => 1 / ((p.1 : ℝ) ^ 2)) :=
        hnat.comp_injective (fun a b h => Subtype.ext (Subtype.ext h))
      refine (hsub.mul_left (2 * (Q : ℝ) ^ 2)).congr fun p => ?_
      ring
    have hle_tsum : (∑' p : ↑(S : Set Nat.Primes)ᶜ, log (factor k p.1)) ≤
        ∑' p : ↑(S : Set Nat.Primes)ᶜ, 2 * (Q : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2) :=
      hsum_comp.tsum_le_tsum hterm_tail hsum_rhs
    have hinj : Function.Injective (fun p : ↑(S : Set Nat.Primes)ᶜ => ((p.1 : ℕ) - (P + 1))) := by
      intro a b hab
      dsimp only at hab
      have ha : P + 1 ≤ (a.1 : ℕ) := hgt_of_compl a
      have hb : P + 1 ≤ (b.1 : ℕ) := hgt_of_compl b
      have heq : (a.1 : ℕ) = (b.1 : ℕ) := by omega
      exact Subtype.ext (Subtype.ext heq)
    have hsum_shift : Summable (fun m : ℕ => 2 * (Q : ℝ) ^ 2 / ((P + 1 + m : ℝ) ^ 2)) := by
      have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have h1 : Summable (fun m : ℕ => 1 / ((P + 1 + m : ℝ) ^ 2)) := by
        refine (hnat.comp_injective (fun a b (h : P + 1 + a = P + 1 + b) => by omega)).congr fun m => ?_
        dsimp
        push_cast
        ring_nf
      refine (h1.mul_left (2 * (Q : ℝ) ^ 2)).congr fun m => ?_
      ring
    have hle_shift : (∑' p : ↑(S : Set Nat.Primes)ᶜ, 2 * (Q : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2)) ≤
        ∑' m : ℕ, 2 * (Q : ℝ) ^ 2 / ((P + 1 + m : ℝ) ^ 2) := by
      refine hsum_rhs.tsum_le_tsum_of_inj (fun p => (p.1 : ℕ) - (P + 1)) hinj
        (fun _ _ => by positivity) (fun p => ?_) hsum_shift
      have hp_ge := hgt_of_compl p
      rw [show (P : ℝ) + 1 + (((p.1 : ℕ) - (P + 1) : ℕ) : ℝ) = (p.1 : ℝ) by
        exact_mod_cast Nat.add_sub_of_le hp_ge]
    have htele := tsum_inv_sq_shift_le P hP_pos
    calc (∑' p : ↑(S : Set Nat.Primes)ᶜ, log (factor k p.1))
        ≤ ∑' p : ↑(S : Set Nat.Primes)ᶜ, 2 * (Q : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2) := hle_tsum
      _ ≤ ∑' m : ℕ, 2 * (Q : ℝ) ^ 2 / ((P + 1 + m : ℝ) ^ 2) := hle_shift
      _ = 2 * (Q : ℝ) ^ 2 * ∑' m : ℕ, 1 / ((P + 1 + m : ℝ) ^ 2) := by
          simp_rw [← mul_one_div (2 * (Q : ℝ) ^ 2)]
          exact tsum_mul_left
      _ ≤ 2 * (Q : ℝ) ^ 2 * (1 / (P : ℝ)) := by gcongr
      _ = (Q : ℝ) := by
          have hQ0 : (Q : ℝ) ≠ 0 := by positivity
          simp only [P, Nat.cast_mul, Nat.cast_ofNat]
          field_simp
  have hP_cast : (P : ℝ) = 2 * (Q : ℝ) := by simp [P, Nat.cast_mul]
  calc (∑ p ∈ S, log (factor k p)) + ∑' p : ↑(S : Set Nat.Primes)ᶜ, log (factor k p)
      ≤ ((P : ℝ) + 1) * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (Q : ℝ) :=
        add_le_add hS_bound htail_bound
    _ = (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
          ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) +
        (3 ^ (k / 3 + 1) : ℝ) := by
        rw [hP_cast]
        norm_cast

private lemma log_c_lower {k : ℕ} (hk : 6 ≤ k) :
    (Nat.primeCounting (3 ^ (k / 3 - 1)) : ℝ) ≤ log (c k) := by
  have hk1 : 1 ≤ k := by omega
  rw [log_c_eq_tsum hk1]
  let M : ℕ := 3 ^ (k / 3 - 1)
  let T : Finset Nat.Primes := (Finset.range (M + 1)).subtype Nat.Prime
  have hT_le : (∑ p ∈ T, log (factor k p)) ≤ ∑' p : Nat.Primes, log (factor k p) :=
    (summable_log_factor hk1).sum_le_tsum T (fun p _ => log_nonneg (one_le_factor hk1 p))
  have hT_term : ∀ p ∈ T, (1 : ℝ) ≤ log (factor k p) := by
    intro p hp
    have hp_lt : (p : ℕ) < M + 1 := Finset.mem_range.mp (Finset.mem_subtype.mp hp)
    have hp_le : (p : ℕ) ≤ M := Nat.lt_succ_iff.mp hp_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hsum := summable_li_term k hp2
    have h2_term : (3 : ℝ) ^ k / (p : ℝ) ^ 3 ≤
        ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) := by
      have h0 := hsum.le_tsum 2 (fun j _ => by positivity)
      norm_num at h0
      exact h0
    have hp3_le : (p : ℝ) ^ 3 ≤ (3 : ℝ) ^ (k - 3) := by
      have h1 : (p : ℕ) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hp_le 3
      have h2 : M ^ 3 = 3 ^ (3 * (k / 3 - 1)) := by simp [M, ← pow_mul, mul_comm]
      have h3 : 3 * (k / 3 - 1) ≤ k - 3 := by omega
      have h4 : (p : ℕ) ^ 3 ≤ 3 ^ (k - 3) := h1.trans (h2 ▸ Nat.pow_le_pow_right (by norm_num) h3)
      exact_mod_cast h4
    have hli_ge : (27 : ℝ) ≤ ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) := by
      have hk3 : (3 : ℝ) ^ k = (27 : ℝ) * (3 : ℝ) ^ (k - 3) := by
        have : k = 3 + (k - 3) := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      calc (27 : ℝ) = (27 : ℝ) * (3 : ℝ) ^ (k - 3) / (3 : ℝ) ^ (k - 3) := by
            have : (0 : ℝ) < (3 : ℝ) ^ (k - 3) := by positivity
            field_simp
        _ = (3 : ℝ) ^ k / (3 : ℝ) ^ (k - 3) := by rw [hk3]
        _ ≤ (3 : ℝ) ^ k / (p : ℝ) ^ 3 := by gcongr
        _ ≤ ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1)) := h2_term
    have hf_ge : exp 1 ≤ factor k p := by
      have h1p : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hexp : exp 1 ≤ (14 : ℝ) := by linarith [exp_one_lt_d9]
      unfold factor
      calc exp 1 ≤ (14 : ℝ) := hexp
        _ = (1 + 27) * (1 / 2 : ℝ) := by norm_num
        _ ≤ (1 + ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1))) * (1 - 1 / (p : ℝ)) := by
            gcongr
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log (factor k p) := log_le_log (exp_pos 1) hf_ge
  have hT_sum : (T.card : ℝ) ≤ ∑ p ∈ T, log (factor k p) := by
    calc (T.card : ℝ) = ∑ _p ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ T, log (factor k p) := Finset.sum_le_sum hT_term
  have hT_card : T.card = Nat.primeCounting M := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    refine Finset.card_bij (fun p _ => (p : ℕ)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.prop⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      exact ⟨⟨n, hn.2⟩, Finset.mem_subtype.mpr (Finset.mem_range.mpr hn.1), rfl⟩
  rw [hT_card] at hT_sum
  exact hT_sum.trans hT_le

private lemma log_succ_le_quarter (x : ℝ) (hx : 100 ≤ x) : log (x + 1) ≤ x / 4 := by
  have hsqrt : log (x + 1) = 2 * log (√(x + 1)) := by
    symm
    rw [← Real.log_rpow (by positivity), rpow_two, sq_sqrt (by positivity)]
  have h2 : log (√(x + 1)) ≤ √(x + 1) - 1 := log_le_sub_one_of_pos (by positivity)
  have h3 : 2 * √(x + 1) ≤ x / 4 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)]
    rw [mul_pow, sq_sqrt (by positivity)]
    nlinarith
  linarith

private noncomputable def upperSeq (k : ℕ) : ℝ :=
  log ((2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
    ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ)) / (k : ℝ)

private noncomputable def lowerSeq (k : ℕ) : ℝ :=
  log (((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
    log (3 ^ (k / 3 - 1) : ℝ)) / (k : ℝ)

private lemma half_lt_log_two : (1 / 2 : ℝ) < log 2 := by
  rw [← exp_lt_exp, exp_log (by norm_num)]
  have : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have hlt : exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [this]
    linarith [exp_one_lt_d9]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt

private lemma log_four_le_two : log (4 : ℝ) ≤ 2 := by
  rw [← exp_le_exp, exp_log (by norm_num)]
  have h25 : (2.5 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have hexp2 : (4 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
  rw [← exp_nat_mul] at hexp2
  simpa using hexp2

private lemma eventually_log_log_c_le_upper :
    ∀ᶠ k : ℕ in atTop, log (log (c k)) / (k : ℝ) ≤ upperSeq k := by
  filter_upwards [eventually_ge_atTop 6] with k hk
  have hlogc_pos : 0 < log (c k) := by
    have hpc : (1 : ℝ) ≤ Nat.primeCounting (3 ^ (k / 3 - 1)) := by
      have h3 : 3 ≤ 3 ^ (k / 3 - 1) := by
        have : 1 ≤ k / 3 - 1 := by omega
        exact le_self_pow₀ (by norm_num) (by omega)
      have h2mem : 2 ∈ Nat.primesLE 3 := Nat.mem_primesLE.mpr ⟨by norm_num, Nat.prime_two⟩
      have : 1 ≤ Nat.primeCounting 3 := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        exact Finset.card_pos.mpr ⟨2, h2mem⟩
      exact_mod_cast this.trans (Nat.monotone_primeCounting h3)
    linarith [log_c_lower hk]
  unfold upperSeq
  gcongr
  exact log_c_upper (by omega)

private lemma eventually_lower_le_log_log_c :
    ∀ᶠ k : ℕ in atTop, lowerSeq k ≤ log (log (c k)) / (k : ℝ) := by
  filter_upwards [eventually_ge_atTop 30] with k hk
  have hM_ge : (3 ^ 9 : ℝ) ≤ (3 ^ (k / 3 - 1) : ℝ) := by
    have : 9 ≤ k / 3 - 1 := by omega
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  have hnum_ge : (3 ^ (k / 3 - 1) : ℝ) / 4 ≤
      (3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left half_lt_log_two.le (by positivity : 0 ≤ (3 ^ (k / 3 - 1) : ℝ))
    have h2 := log_succ_le_quarter (3 ^ (k / 3 - 1) : ℝ) (by linarith [show (100 : ℝ) ≤ 3 ^ 9 by norm_num])
    linarith
  have hnum_pos : 0 < (3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1) := by
    linarith [show (0 : ℝ) < (3 ^ (k / 3 - 1) : ℝ) / 4 by positivity]
  have hden_pos : 0 < log (3 ^ (k / 3 - 1) : ℝ) :=
    log_pos (by linarith [show (1 : ℝ) < 3 ^ 9 by norm_num])
  have hpi_ge := Chebyshev.pi_ge (3 ^ (k / 3 - 1))
  have hpi_ge' : ((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
      log (3 ^ (k / 3 - 1) : ℝ) ≤ (Nat.primeCounting (3 ^ (k / 3 - 1)) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_pow] using hpi_ge
  have hle_logc := hpi_ge'.trans (log_c_lower (by omega))
  unfold lowerSeq
  gcongr

private lemma upperSeq_tendsto : Tendsto upperSeq atTop (nhds (log 3 / 3)) := by
  have hlog_div : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa using this
  have h1 : ∀ᶠ k : ℕ in atTop, upperSeq k ≤ log 3 / 3 +
      log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hQ_le : (3 ^ (k / 3 + 1) : ℝ) ≤ 3 * (3 : ℝ) ^ ((k : ℝ) / 3) := by
      have h1a : (3 ^ (k / 3 + 1) : ℝ) = 3 * (3 : ℝ) ^ (k / 3 : ℕ) := by rw [pow_succ']
      have h2a : (3 : ℝ) ^ (k / 3 : ℕ) ≤ (3 : ℝ) ^ ((k : ℝ) / 3) := by
        rw [← rpow_natCast]
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (3 : ℝ) * (k / 3 : ℕ) ≤ k := by exact_mod_cast Nat.mul_div_le k 3
        linarith
      linarith
    have hpoly_ge : (1 : ℝ) ≤ (k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) := by
      have hlog4 : (1 : ℝ) ≤ log 4 := by
        rw [← exp_le_exp, exp_log (by norm_num)]
        linarith [exp_one_lt_d9]
      have hlogk : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by linarith)
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
      have : 1 ≤ (k + 1 : ℝ) * log 4 := by nlinarith
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k) hlogk]
    have h3pow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ ((k : ℝ) / 3) :=
      one_le_rpow (by norm_num) (by positivity)
    have hinside_le : (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
          ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ) ≤
        (3 : ℝ) ^ ((k : ℝ) / 3) * (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) := by
      have hA : 2 * (3 ^ (k / 3 + 1) : ℝ) + 1 ≤ 7 * (3 : ℝ) ^ ((k : ℝ) / 3) := by linarith
      have hA2 : (3 ^ (k / 3 + 1) : ℝ) ≤ 3 * (3 : ℝ) ^ ((k : ℝ) / 3) := hQ_le
      have hmul1 : (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
            ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) ≤
          7 * (3 : ℝ) ^ ((k : ℝ) / 3) * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hA (by linarith)
      have hmul2 : 3 * (3 : ℝ) ^ ((k : ℝ) / 3) ≤ 9 * (3 : ℝ) ^ ((k : ℝ) / 3) := by linarith
      linarith [show 7 * (3 : ℝ) ^ ((k : ℝ) / 3) * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) +
          3 * (3 : ℝ) ^ ((k : ℝ) / 3) ≤
          (3 : ℝ) ^ ((k : ℝ) / 3) * (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) by
        have : 0 ≤ (3 : ℝ) ^ ((k : ℝ) / 3) := by positivity
        nlinarith]
    have hlog_le : log ((2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
          ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ)) ≤
        ((k : ℝ) / 3) * log 3 + log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) := by
      have hpos1 : 0 < (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
          ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ) := by positivity
      calc log ((2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
            ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ))
          ≤ log ((3 : ℝ) ^ ((k : ℝ) / 3) * (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1))) :=
            log_le_log hpos1 hinside_le
        _ = log ((3 : ℝ) ^ ((k : ℝ) / 3)) + log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) :=
            log_mul (by positivity) (by positivity)
        _ = ((k : ℝ) / 3) * log 3 + log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) := by
            rw [log_rpow (by norm_num)]
    have hdiv : upperSeq k ≤ (((k : ℝ) / 3) * log 3 +
        log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1))) / (k : ℝ) :=
      div_le_div_of_nonneg_right hlog_le (by positivity)
    have heq : (((k : ℝ) / 3) * log 3 +
        log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1))) / (k : ℝ) =
        log 3 / 3 + log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) / (k : ℝ) := by
      field_simp
    linarith
  have h2 : ∀ᶠ k : ℕ in atTop, log 3 / 3 ≤ upperSeq k := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h3pow_ge : (3 : ℝ) ^ ((k : ℝ) / 3) ≤ (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
        ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ) := by
      have h1a : (3 : ℝ) ^ ((k : ℝ) / 3) ≤ (3 ^ (k / 3 + 1) : ℝ) := by
        rw [← rpow_natCast]
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (k : ℝ) ≤ 3 * ((k / 3 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * (k / 3 + 1))
        linarith
      have h2a : 0 ≤ (2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
          ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) := by
        have : 0 ≤ log 4 := log_nonneg (by norm_num)
        have : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by linarith)
        positivity
      linarith
    have hlog_ge : ((k : ℝ) / 3) * log 3 ≤ log ((2 * (3 ^ (k / 3 + 1) : ℝ) + 1) *
        ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1)) + (3 ^ (k / 3 + 1) : ℝ)) := by
      rw [← log_rpow (by norm_num : (0 : ℝ) < 3)]
      exact log_le_log (by positivity) h3pow_ge
    have hdiv : (((k : ℝ) / 3) * log 3) / (k : ℝ) ≤ upperSeq k :=
      div_le_div_of_nonneg_right hlog_ge hk_pos.le
    have heq : (((k : ℝ) / 3) * log 3) / (k : ℝ) = log 3 / 3 := by field_simp
    linarith
  have herr_lim : Tendsto (fun k : ℕ =>
      log 3 / 3 + log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) / (k : ℝ))
      atTop (nhds (log 3 / 3)) := by
    have hsub : Tendsto (fun k : ℕ =>
        log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) / (k : ℝ))
        atTop (nhds 0) := by
      have hle_ev : ∀ᶠ k : ℕ in atTop,
          0 ≤ log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) / (k : ℝ) ∧
          log (9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1)) / (k : ℝ) ≤
            log (100 * (k : ℝ) ^ 2) / (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 10] with k hk
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hlogk : log ((k : ℝ) + 1) ≤ (k : ℝ) := by
          linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have harg_ge : 1 ≤ 9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1) := by
          have : 0 ≤ log 4 := log_nonneg (by norm_num)
          have : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by linarith)
          have : 0 ≤ (k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) := by positivity
          linarith
        have harg_le : 9 * ((k + 1 : ℝ) * log 4 + (k : ℝ) * log ((k : ℝ) + 1) + 1) ≤ 100 * (k : ℝ) ^ 2 := by
          have hk_ge : (10 : ℝ) ≤ k := by exact_mod_cast hk
          have h1a : (k + 1 : ℝ) * log 4 ≤ (k + 1 : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left log_four_le_two (by positivity)
          have h1b : (k : ℝ) * log ((k : ℝ) + 1) ≤ (k : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hlogk (by positivity)
          nlinarith
        refine ⟨div_nonneg (log_nonneg harg_ge) hk_pos.le, ?_⟩
        gcongr
      have hdom_lim : Tendsto (fun k : ℕ => log (100 * (k : ℝ) ^ 2) / (k : ℝ)) atTop (nhds 0) := by
        have heq : ∀ᶠ k : ℕ in atTop,
            log 100 / (k : ℝ) + 2 * (log (k : ℝ) / (k : ℝ)) = log (100 * (k : ℝ) ^ 2) / (k : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
          rw [log_mul (by norm_num) (by positivity), log_pow]
          push_cast
          ring
        refine Tendsto.congr' heq ?_
        have h0a : Tendsto (fun k : ℕ => log 100 / (k : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h0b : Tendsto (fun k : ℕ => 2 * (log (k : ℝ) / (k : ℝ))) atTop (nhds (2 * 0)) :=
          (hlog_div.comp tendsto_natCast_atTop_atTop).const_mul 2
        simpa using h0a.add h0b
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
        (hle_ev.mono fun _ h => h.1) (hle_ev.mono fun _ h => h.2)
    simpa using tendsto_const_nhds.add hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim h2 h1

private lemma lowerSeq_tendsto : Tendsto lowerSeq atTop (nhds (log 3 / 3)) := by
  have hlog_div : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa using this
  have h1 : ∀ᶠ k : ℕ in atTop,
      log 3 / 3 - (2 * log 3 + log (4 * (k : ℝ) * log 3)) / (k : ℝ) ≤ lowerSeq k := by
    filter_upwards [eventually_ge_atTop 30] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hM_ge : (3 ^ 9 : ℝ) ≤ (3 ^ (k / 3 - 1) : ℝ) := by
      have : 9 ≤ k / 3 - 1 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
    have hM_rpow : (3 : ℝ) ^ ((k : ℝ) / 3 - 2) ≤ (3 ^ (k / 3 - 1) : ℝ) := by
      rw [← rpow_natCast]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hk_div_r : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (by omega : k ≤ 3 * (k / 3) + 3)
      rw [Nat.cast_sub (by omega : 1 ≤ k / 3), Nat.cast_one]
      linarith
    have hnum_ge : (3 ^ (k / 3 - 1) : ℝ) / 4 ≤
        (3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1) := by
      have ha := mul_le_mul_of_nonneg_left half_lt_log_two.le (by positivity : 0 ≤ (3 ^ (k / 3 - 1) : ℝ))
      have hb := log_succ_le_quarter (3 ^ (k / 3 - 1) : ℝ) (by linarith [show (100 : ℝ) ≤ 3 ^ 9 by norm_num])
      linarith
    have hden_le : log (3 ^ (k / 3 - 1) : ℝ) ≤ (k : ℝ) * log 3 := by
      rw [log_pow]
      have hle : ((k / 3 - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k / 3 - 1 ≤ k)
      exact mul_le_mul_of_nonneg_right hle (log_nonneg (by norm_num))
    have hden_pos : 0 < log (3 ^ (k / 3 - 1) : ℝ) :=
      log_pos (by linarith [show (1 : ℝ) < 3 ^ 9 by norm_num])
    have hlog3_pos : 0 < log 3 := log_pos (by norm_num)
    have hquot_ge : (3 : ℝ) ^ ((k : ℝ) / 3 - 2) / (4 * (k : ℝ) * log 3) ≤
        ((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
          log (3 ^ (k / 3 - 1) : ℝ) := by
      have h1a : (3 ^ (k / 3 - 1) : ℝ) / (4 * (k : ℝ) * log 3) ≤
          ((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
            log (3 ^ (k / 3 - 1) : ℝ) := by
        calc (3 ^ (k / 3 - 1) : ℝ) / (4 * (k : ℝ) * log 3)
            = ((3 ^ (k / 3 - 1) : ℝ) / 4) / ((k : ℝ) * log 3) := by ring
          _ ≤ ((3 ^ (k / 3 - 1) : ℝ) / 4) / log (3 ^ (k / 3 - 1) : ℝ) := by gcongr
          _ ≤ ((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
                log (3 ^ (k / 3 - 1) : ℝ) := by gcongr
      have h1b : (3 : ℝ) ^ ((k : ℝ) / 3 - 2) / (4 * (k : ℝ) * log 3) ≤
          (3 ^ (k / 3 - 1) : ℝ) / (4 * (k : ℝ) * log 3) := by gcongr
      exact h1b.trans h1a
    have hlog_ge : ((k : ℝ) / 3 - 2) * log 3 - log (4 * (k : ℝ) * log 3) ≤
        log (((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
          log (3 ^ (k / 3 - 1) : ℝ)) := by
      have hpos_lhs : 0 < (3 : ℝ) ^ ((k : ℝ) / 3 - 2) / (4 * (k : ℝ) * log 3) := by positivity
      calc ((k : ℝ) / 3 - 2) * log 3 - log (4 * (k : ℝ) * log 3)
          = log ((3 : ℝ) ^ ((k : ℝ) / 3 - 2)) - log (4 * (k : ℝ) * log 3) := by
            rw [log_rpow (by norm_num)]
        _ = log ((3 : ℝ) ^ ((k : ℝ) / 3 - 2) / (4 * (k : ℝ) * log 3)) := by
            rw [log_div (by positivity) (by positivity)]
        _ ≤ log (((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
              log (3 ^ (k / 3 - 1) : ℝ)) := log_le_log hpos_lhs hquot_ge
    have hdiv : (((k : ℝ) / 3 - 2) * log 3 - log (4 * (k : ℝ) * log 3)) / (k : ℝ) ≤ lowerSeq k :=
      div_le_div_of_nonneg_right hlog_ge hk_pos.le
    have heq1 : (((k : ℝ) / 3 - 2) * log 3 - log (4 * (k : ℝ) * log 3)) / (k : ℝ) =
        log 3 / 3 - (2 * log 3 + log (4 * (k : ℝ) * log 3)) / (k : ℝ) := by
      field_simp
      ring
    linarith
  have h2 : ∀ᶠ k : ℕ in atTop, lowerSeq k ≤ log 3 / 3 := by
    filter_upwards [eventually_ge_atTop 30] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hM_ge : (3 ^ 9 : ℝ) ≤ (3 ^ (k / 3 - 1) : ℝ) := by
      have : 9 ≤ k / 3 - 1 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
    have hden_ge : 1 ≤ log (3 ^ (k / 3 - 1) : ℝ) := by
      rw [← exp_le_exp, exp_log (by positivity)]
      linarith [exp_one_lt_d9, show (3 : ℝ) ≤ 3 ^ 9 by norm_num]
    have hlog2 : log 2 ≤ 1 := by
      rw [← exp_le_exp, exp_log (by norm_num)]
      linarith [exp_one_gt_d9]
    have hnum_pos : 0 < (3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1) := by
      have ha := mul_le_mul_of_nonneg_left half_lt_log_two.le (by positivity : 0 ≤ (3 ^ (k / 3 - 1) : ℝ))
      have hb := log_succ_le_quarter (3 ^ (k / 3 - 1) : ℝ) (by linarith [show (100 : ℝ) ≤ 3 ^ 9 by norm_num])
      linarith [show (0 : ℝ) < (3 ^ (k / 3 - 1) : ℝ) / 4 by positivity]
    have hquot_le : ((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
        log (3 ^ (k / 3 - 1) : ℝ) ≤ (3 ^ (k / 3 - 1) : ℝ) := by
      have h1a : (3 ^ (k / 3 - 1) : ℝ) * log 2 ≤ (3 ^ (k / 3 - 1) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have h1b : 0 ≤ log ((3 ^ (k / 3 - 1) : ℝ) + 1) :=
        log_nonneg (by linarith [show (1 : ℝ) ≤ 3 ^ 9 by norm_num])
      exact (div_le_self hnum_pos.le hden_ge).trans (by linarith)
    have hlog_le : log (((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
        log (3 ^ (k / 3 - 1) : ℝ)) ≤ (k : ℝ) / 3 * log 3 := by
      have hpos : 0 < ((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
          log (3 ^ (k / 3 - 1) : ℝ) := div_pos hnum_pos (by linarith)
      calc log (((3 ^ (k / 3 - 1) : ℝ) * log 2 - log ((3 ^ (k / 3 - 1) : ℝ) + 1)) /
            log (3 ^ (k / 3 - 1) : ℝ))
          ≤ log (3 ^ (k / 3 - 1) : ℝ) := log_le_log hpos hquot_le
        _ = ((k / 3 - 1 : ℕ) : ℝ) * log 3 := by rw [log_pow]
        _ ≤ ((k : ℝ) / 3) * log 3 := by
            have hlog3 : 0 ≤ log 3 := log_nonneg (by norm_num)
            have hdiv_le : ((k / 3 - 1 : ℕ) : ℝ) ≤ (k : ℝ) / 3 := by
              have h2a : (3 : ℝ) * ((k / 3 - 1 : ℕ) : ℝ) ≤ k := by
                exact_mod_cast (by omega : 3 * (k / 3 - 1) ≤ k)
              linarith
            gcongr
    have hdiv : lowerSeq k ≤ ((k : ℝ) / 3 * log 3) / (k : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hk_pos.le
    have heq : ((k : ℝ) / 3 * log 3) / (k : ℝ) = log 3 / 3 := by field_simp
    linarith
  have herr_lim : Tendsto (fun k : ℕ =>
      log 3 / 3 - (2 * log 3 + log (4 * (k : ℝ) * log 3)) / (k : ℝ))
      atTop (nhds (log 3 / 3)) := by
    have hsub : Tendsto (fun k : ℕ => (2 * log 3 + log (4 * (k : ℝ) * log 3)) / (k : ℝ))
        atTop (nhds 0) := by
      have heq : ∀ᶠ k : ℕ in atTop,
          (2 * log 3 + log (4 * log 3)) / (k : ℝ) + log (k : ℝ) / (k : ℝ) =
            (2 * log 3 + log (4 * (k : ℝ) * log 3)) / (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        have hlog3 : 0 < log 3 := log_pos (by norm_num)
        rw [show 4 * (k : ℝ) * log 3 = (4 * log 3) * (k : ℝ) by ring]
        rw [log_mul (by positivity) hk_pos.ne']
        ring
      refine Tendsto.congr' heq ?_
      have h0a : Tendsto (fun k : ℕ => (2 * log 3 + log (4 * log 3)) / (k : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h0b : Tendsto (fun k : ℕ => log (k : ℝ) / (k : ℝ)) atTop (nhds 0) :=
        hlog_div.comp tendsto_natCast_atTop_atTop
      simpa using h0a.add h0b
    simpa using tendsto_const_nhds.sub hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_lim tendsto_const_nhds h1 h2

theorem main_proof : ∃ L : ℝ, Filter.Tendsto (fun k : ℕ => Real.log (Real.log (c k)) / (k : ℝ))
    Filter.atTop (nhds L) :=
  ⟨log 3 / 3, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    lowerSeq_tendsto upperSeq_tendsto eventually_lower_le_log_log_c eventually_log_log_c_le_upper⟩

end OMA.S_oeis_a361132_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a361132.main :=
  OMA.S_oeis_a361132_Proof.main_proof
