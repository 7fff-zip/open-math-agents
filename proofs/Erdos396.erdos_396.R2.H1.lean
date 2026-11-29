import OMAReductions.R_Erdos396_erdos_396_R2

/-! Sum the valuations of the individual factors in the descending factorial. -/

-- Credit: @SulkBash.
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B hB _
  let M := B.factorial ^ ((k + 1) ^ 2)
  have he : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
  have htwo : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hM : k + 1 < M :=
    htwo.trans_le ((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.pow_le_pow_left (hB.trans (Nat.self_le_factorial B)) _))
  refine ⟨M, hM, fun p hp h => hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h), ?_⟩
  intro t p hp hpB
  let n := M * (t + 1) - 1
  change (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hpM : p ^ ((k + 1) ^ 2) ∣ n + 1 := by
    rw [show n + 1 = M * (t + 1) by omega]
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpB) _).mul_right _
  have hcb := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (hpM.trans (Nat.succ_dvd_centralBinom n))
  have hpk := (pow_dvd_pow p he).trans hpM
  have hne (i) (hi : i ∈ range (k + 1)) : n - i ≠ 0 := by
    have := mem_range.mp hi
    omega
  calc
    _ = ∑ i ∈ range (k + 1), (n - i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hne]
    _ ≤ ∑ i ∈ range (k + 1), k := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      by_contra! h
      have hd := (hp.pow_dvd_iff_le_factorization (hne i hi)).2 h
      have hsub := Nat.dvd_sub hpk hd
      rw [show n + 1 - (n - i) = i + 1 by omega] at hsub
      have := Nat.le_of_dvd (Nat.succ_pos _) hsub
      have := Nat.pow_le_pow_left hp.two_le (k + 1)
      omega
    _ ≤ _ := by
      simp only [sum_const, card_range, smul_eq_mul]
      nlinarith
