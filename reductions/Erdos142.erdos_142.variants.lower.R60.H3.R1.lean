import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-! Between successive lengths M and M², a block cover loses at most a
factor of two in density, and the logarithm grows by at most a factor of two. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1

open Erdos142 Filter Real

/-- An inverse-cube density bound only at lengths 2^(2^m).
The quasipolynomial bound of Theorem 1.1 of Quasipolynomial Bounds for
Arithmetic Progressions implies this estimate for each fixed length k. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, let t := 2 ^ m; r k (2 ^ t) * t ^ 3 ≤ 2 ^ t

/-- Cover [1,N] by blocks of length M and translate each block to [1,M].
The last, possibly incomplete block costs at most one full block. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 0 < M → M ≤ N → M * r k N ≤ (N + M) * r k M

lemma interpolate_card {k M N t : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (ht : 8 ≤ t) (hsparse : r k M * t ^ 3 ≤ M)
    (hcover : M * r k N ≤ (N + M) * r k M) :
    r k N * (2 * t) ^ 2 ≤ N := by
  have hcost : 8 * t ^ 2 ≤ t ^ 3 := by
    calc
      8 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ ht
      _ = t ^ 3 := by ring
  refine Nat.le_of_mul_le_mul_left ?_ hM
  calc
    M * (r k N * (2 * t) ^ 2) = (M * r k N) * (2 * t) ^ 2 := by ring
    _ ≤ ((N + M) * r k M) * (2 * t) ^ 2 := Nat.mul_le_mul_right _ hcover
    _ ≤ ((N + N) * r k M) * (2 * t) ^ 2 := by gcongr
    _ = N * (r k M * (8 * t ^ 2)) := by ring
    _ ≤ N * (r k M * t ^ 3) := by gcongr
    _ ≤ N * M := Nat.mul_le_mul_left _ hsparse
    _ = M * N := Nat.mul_comm _ _

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H3 := by
  intro sparse cover k hk hres
  obtain ⟨m₀, hm₀⟩ := sparse k hk hres
  refine ⟨1, zero_lt_one, eventually_atTop.2 ⟨2 ^ (2 ^ (max 3 m₀) : ℕ), ?_⟩⟩
  intro N hN
  let j := Nat.log 2 N
  let m := Nat.log 2 j
  let t : ℕ := 2 ^ m
  let M : ℕ := 2 ^ t
  have hj : 2 ^ (max 3 m₀) ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hm : max 3 m₀ ≤ m := Nat.le_log_of_pow_le (by decide) hj
  have ht : 8 ≤ t := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_left 3 m₀).trans hm)
  have hjpos : 0 < j := (by positivity : 0 < (2 : ℕ) ^ (max 3 m₀)).trans_le hj
  have hNpos : 0 < N := (by positivity : 0 < (2 : ℕ) ^ (2 ^ (max 3 m₀) : ℕ)).trans_le hN
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hMN : M ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_log_le_self 2 hjpos.ne')).trans
      (Nat.pow_log_le_self 2 hNpos.ne')
  have hcard := interpolate_card hMpos hMN ht (hm₀ m ((le_max_right 3 m₀).trans hm))
    (cover k M N hMpos hMN)
  have hjsucc : j + 1 ≤ 2 * t := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
    simpa [t, m, pow_succ, Nat.mul_comm] using Nat.succ_le_of_lt h
  have hupper : N ≤ 2 ^ (2 * t) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide) hjsucc)
  have hlogTwo : log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : log (N : ℝ) ≤ (2 * t : ℕ) := by
    calc
      log (N : ℝ) ≤ log ((2 : ℝ) ^ (2 * t)) :=
        Real.log_le_log (by exact_mod_cast hNpos) (by exact_mod_cast hupper)
      _ = (2 * t : ℕ) * log (2 : ℝ) := Real.log_pow _ _
      _ ≤ (2 * t : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left hlogTwo (by positivity)
      _ = _ := mul_one _
  have hNtwo : 2 ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ t by omega) : 2 ^ 1 ≤ M).trans hMN
  have hlogpos : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  apply (le_div_iff₀ (sq_pos_of_pos hlogpos)).2
  calc
    (r k N : ℝ) * log (N : ℝ) ^ 2 ≤ (r k N : ℝ) * ((2 * t : ℕ) : ℝ) ^ 2 := by gcongr
    _ ≤ (N : ℝ) := by exact_mod_cast hcard

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1
