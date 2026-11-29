import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7

/-!
Consecutive test lengths satisfy M' = M², so the logarithm grows by at most
a factor of two between them. The covering inequality then transfers a cubic
logarithmic saving to all lengths. One factor of the logarithm is available
to obtain little-o at the quadratic scale.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1

open Asymptotics Erdos142 Filter Real

/-- A finite cubic density saving at the sparse interval lengths M = 2^(2^j). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ j : ℕ in atTop,
    let M : ℕ := 2 ^ (2 ^ j : ℕ)
    (r k M : ℝ) * (log (M : ℝ)) ^ 3 ≤ M

/-- Covering by translates of length-M intervals costs at most a factor of two
in density, including the final incomplete interval. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    M * r k N ≤ 2 * N * r k M

lemma bracket_length (J N : ℕ) (hN : 2 ^ (2 ^ J : ℕ) ≤ N) :
    ∃ j ≥ J, let M : ℕ := 2 ^ (2 ^ j : ℕ)
             M ≤ N ∧ N ≤ M ^ 2 := by
  let t := Nat.log 2 N
  let j := Nat.log 2 t
  have ht : 2 ^ J ≤ t := Nat.le_log_of_pow_le (by decide) hN
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) ht
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨j, hj, ?_, ?_⟩
  · exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      (Nat.pow_log_le_self 2 htpos.ne')).trans (Nat.pow_log_le_self 2 hNpos.ne')
  · have hnext : t + 1 ≤ 2 ^ j * 2 := by
      simpa [j, pow_succ] using Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t)
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (pow_le_pow_right₀ (by decide) hnext)

lemma transfer_cubic {k M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) (hsq : N ≤ M ^ 2)
    (hlocal : (r k M : ℝ) * (log (M : ℝ)) ^ 3 ≤ M)
    (hcover : M * r k N ≤ 2 * N * r k M) :
    (r k N : ℝ) * (log (N : ℝ)) ^ 3 ≤ 16 * N := by
  have hpositive : (0 : ℝ) < M := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hMN
  have hlog : log (N : ℝ) ≤ 2 * log (M : ℝ) := by
    simpa only [log_pow, Nat.cast_ofNat] using
      log_le_log hNpos (show (N : ℝ) ≤ (M : ℝ) ^ 2 by exact_mod_cast hsq)
  have hnlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hM.trans_le hMN)
  have hmlog : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
  have hc : (M : ℝ) * r k N ≤ 2 * N * (r k M : ℝ) := by exact_mod_cast hcover
  apply le_of_mul_le_mul_left _ hpositive
  calc
    (M : ℝ) * (r k N * log (N : ℝ) ^ 3) ≤
        (2 * N * (r k M : ℝ)) * (2 * log (M : ℝ)) ^ 3 := by
      rw [← mul_assoc]
      gcongr
    _ = (16 * N) * ((r k M : ℝ) * log (M : ℝ) ^ 3) := by ring
    _ ≤ (16 * N) * M := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7.H1 := by
  intro hsparse hcover k hk
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hsparse k hk)
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ J : ℕ)),
    hlog.eventually (eventually_gt_atTop (16 / ε))] with N hN hlarge
  obtain ⟨j, hj, hlo, hhi⟩ := bracket_length J N hN
  have hpos : 0 < 2 ^ (2 ^ j : ℕ) := by positivity
  have hc := transfer_cubic hpos hlo hhi (hJ j hj) (hcover k _ N hk hpos hlo)
  change 16 / ε < log (N : ℝ) at hlarge
  have hl : 0 < log (N : ℝ) := (div_pos (by norm_num) hε).trans hlarge
  have he : 16 ≤ ε * log (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hlarge]
  rw [rpow_two, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl)]
  apply le_of_mul_le_mul_right _ hl
  calc
    (r k N : ℝ) * log (N : ℝ) ^ 2 * log (N : ℝ) =
        (r k N : ℝ) * log (N : ℝ) ^ 3 := by ring
    _ ≤ (16 : ℝ) * N := hc
    _ ≤ (ε * log (N : ℝ)) * N := by gcongr
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1
