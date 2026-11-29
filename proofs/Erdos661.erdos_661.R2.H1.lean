import OMAReductions.R_Erdos661_erdos_661_R2

-- Credit: @Oceanswave
/-! Monotonicity and dyadic logarithmic envelope for `minimalCrossDistances` (`Erdos661.erdos_661.R2.H1`). -/

open EuclideanGeometry
open scoped Classical

private lemma minimalCrossDistances_mono {m n : ℕ} (hmn : m ≤ n) :
    Erdos661.minimalCrossDistances ℝ² m ≤ Erdos661.minimalCrossDistances ℝ² n := by
  let S (r : ℕ) : Set ℕ :=
    {c : ℕ | ∃ A B : Finset ℝ², A.card = r ∧ B.card = r ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card = c}
  have hSne : (S n).Nonempty := by
    let f : ℕ → ℝ² := fun i => EuclideanSpace.single 0 (i : ℝ)
    have hfinj : Function.Injective f := fun i j hij => by
      have := congrArg (fun v : ℝ² => v 0) hij
      simpa [f] using this
    let A : Finset ℝ² := (Finset.range n).image f
    let B : Finset ℝ² := (Finset.Ico n (2 * n)).image f
    refine ⟨(Erdos661.crossDistanceSet A B).card, A, B, ?_, ?_, ?_, rfl⟩
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
    · rw [Finset.card_image_of_injective _ hfinj, Nat.card_Ico]; omega
    · refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hxB
      have := hfinj hij
      have hi' := Finset.mem_range.mp hi
      have hj' := (Finset.mem_Ico.mp hj).1
      omega
  obtain ⟨A, B, hA, hB, hdisj, hcard⟩ := Nat.sInf_mem hSne
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (hA.symm ▸ hmn)
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (hB.symm ▸ hmn)
  have hsub : Erdos661.crossDistanceSet A' B' ⊆ Erdos661.crossDistanceSet A B :=
    Finset.image_subset_image (Finset.product_subset_product hA'sub hB'sub)
  have hle1 : Erdos661.minimalCrossDistances ℝ² m ≤ (Erdos661.crossDistanceSet A' B').card :=
    Nat.sInf_le ⟨A', B', hA'card, hB'card, hdisj.mono hA'sub hB'sub, rfl⟩
  exact hle1.trans ((Finset.card_le_card hsub).trans (le_of_eq hcard))

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R2.H1 := by
  intro n hn
  let k : ℕ := Nat.log 2 n + 1
  have hnk : n ≤ 2 ^ k := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  refine ⟨minimalCrossDistances_mono hnk, ?_⟩
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
    have hnat : 2 ^ k ≤ 2 * n := by
      change 2 ^ (Nat.log 2 n + 1) ≤ 2 * n
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast hnat
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_le_k : Real.log (n : ℝ) ≤ (k : ℝ) := by
    have hlt : (n : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hlt.le
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hpow : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by simp [Real.log_pow]
    rw [hpow] at h1
    nlinarith
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hlog_le_k
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hk_pos : 0 < Real.sqrt (k : ℝ) := lt_of_lt_of_le hsqrt_pos hsqrt_le
  calc (2 ^ k : ℝ) / Real.sqrt (k : ℝ)
      ≤ (2 * (n : ℝ)) / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_right h2k_le hk_pos.le
    _ ≤ (2 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
