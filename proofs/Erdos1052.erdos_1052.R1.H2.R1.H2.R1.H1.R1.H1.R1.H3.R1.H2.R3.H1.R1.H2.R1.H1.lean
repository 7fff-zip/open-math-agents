import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1

/-!
Credit: @eltociear

The product constraints alone suffice. For z > k, Bernoulli's inequality
in reciprocal form bounds (1 + 1/z)^k by z/(z-k). Compare each factor at
powers 24 and 5, then multiply. The constant 20 also occurs in sibling
reductions via reciprocal sums.
-/

namespace OddPrimeCardinality

private lemma reciprocal_power (z : ℚ) (hz : 0 < z) (k : ℕ) :
    (1 + 1 / z) ^ k * (z - k) ≤ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (1 + 1 / z) * (z - (k + 1 : ℕ)) ≤ z - k := by
      push_cast
      field_simp
      nlinarith only [show (0 : ℚ) ≤ k by positivity]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left step (by positivity)).trans ih

/-- Raising the two local factors to integer powers permits a rational
comparison without logarithms. -/
private lemma factor_bound {z c : ℚ} (hcz : c + 3 ≤ z) (hc : 21 ≤ c) :
    (1 + 5 / z) ^ 24 ≤ ((z + 1) / (z - 2 - c)) ^ 5 := by
  have hz : 0 < z := by linarith
  have hu : 0 ≤ 1 / z := by positivity
  have h5 : 1 + 5 / z ≤ (1 + 1 / z) ^ 5 := by
    simpa [div_eq_mul_inv] using one_add_mul_le_pow (by linarith : -2 ≤ 1 / z) 5
  have h24 : (1 + 1 / z) ^ 24 ≤ (z + 1) / (z - 2 - c) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have h23 := reciprocal_power z hz 23
    norm_num only [Nat.cast_ofNat] at h23
    have h := (mul_le_mul_of_nonneg_left (show z - 2 - c ≤ z - 23 by linarith)
      (show 0 ≤ (1 + 1 / z) ^ 23 by positivity)).trans h23
    calc
      _ = (1 + 1 / z) * ((1 + 1 / z) ^ 23 * (z - 2 - c)) := by ring
      _ ≤ (1 + 1 / z) * z := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ((1 + 1 / z) ^ 5) ^ 24 := pow_le_pow_left₀ (by positivity) h5 _
    _ = ((1 + 1 / z) ^ 24) ^ 5 := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h24 _

lemma card_le_twenty {S : Finset ℕ} (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hi : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (lo : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! hc
  have hc' : (21 : ℚ) ≤ S.card := by exact_mod_cast (show 21 ≤ S.card by omega)
  have compare := Finset.prod_le_prod (s := S)
    (f := fun z : ℕ => (1 + 5 / (z : ℚ)) ^ 24)
    (fun z _ => by positivity)
    (fun z h => factor_bound (c := (S.card : ℚ)) (by exact_mod_cast hz z h) hc')
  rw [Finset.prod_pow, Finset.prod_pow] at compare
  have first := pow_lt_pow_left₀ lo (by norm_num) (by decide : 24 ≠ 0)
  have nonneg : 0 ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_nonneg
    intro z h
    have hpos : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz z h
    exact div_nonneg (by positivity) (by linarith)
  have bad := first.trans_le (compare.trans (pow_le_pow_left₀ nonneg hi 5))
  norm_num at bad

end OddPrimeCardinality

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1.H1 := by
  refine ⟨20, ?_⟩
  intro n hn hs S hS bounds upper
  intros
  apply OddPrimeCardinality.card_le_twenty (fun z hz => (bounds z hz).2) upper
  assumption
