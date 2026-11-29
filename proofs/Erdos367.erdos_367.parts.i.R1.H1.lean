import OMAReductions.R_Erdos367_erdos_367_parts_i_R1

/-!
# Windows of length at most 2

B₂(m) is a sub-product of the prime-power factorisation of m, so it divides m. Hence for
n ≥ 2 and k ≤ 2 the product of B₂ over [n, n + k) is at most (n + k)^k ≤ 4n², and
4n² = n^(2 + log_n 4) with log_n 4 = log 4 / log n → 0.
-/

namespace OMA.Erdos367H1

open Asymptotics Filter Erdos367

lemma B_dvd (m : ℕ) (hm : m ≠ 0) : B 2 m ∣ m := by
  unfold Erdos367.B
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma prod_le (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ (n + k) ^ k := by
  calc ∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ ∏ _m ∈ Finset.Ico n (n + k), (n + k) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro m hm
        rw [Finset.mem_Ico] at hm
        exact (Nat.le_of_dvd (by omega) (B_dvd m (by omega))).trans hm.2.le
    _ = (n + k) ^ k := by rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega

lemma logb_tendsto : Tendsto (fun n : ℕ => Real.logb n 4) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (tendsto_const_nhds (x := Real.log 4)).div_atTop h

end OMA.Erdos367H1

open Asymptotics Filter Erdos367 OMA.Erdos367H1 in
theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1.H1 := by
  intro k hk1 hk2
  refine ⟨fun n => Real.logb n 4, ?_, ?_⟩
  · exact (isLittleO_one_iff ℝ).mpr logb_tendsto
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 := prod_le n k (by omega)
    have h2 : (n + k) ^ k ≤ 4 * n ^ 2 := by
      interval_cases k <;> nlinarith
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (n : ℝ) ^ (2 + Real.logb n 4) = (n : ℝ) ^ 2 * 4 := by
      rw [Real.rpow_add (by linarith), Real.rpow_logb (by linarith) (by linarith) (by norm_num),
        Real.rpow_two]
    rw [h3]
    have h4 : ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ ((4 * n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    have h5 : ((4 * n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 * 4 := by push_cast; ring
    rw [h5] at h4
    exact h4
