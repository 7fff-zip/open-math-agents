import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12

/-! A sparse-scale reduction for prime-length progressions. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2

open Erdos142 Real Filter

/-- A finite-set density estimate tested only at the lengths 2^(2^j).
The quantitative density theorem for progressions gives this estimate since
its saving eventually exceeds every fixed power of the logarithm. -/
def H1 : Prop :=
  ∀ k : ℕ, k.Prime → 3 ≤ k → ∀ᶠ j : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ (2 ^ j : ℕ)) →
      (S : Set ℕ).IsAPOfLengthFree k →
      S.card * (2 ^ j) ^ 3 ≤ 2 ^ (2 ^ j : ℕ)

/-- Divide an extremal set into consecutive blocks of length M and translate
a most populated block to [1,M]. This preserves progression-freeness. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N ≤ (N / M + 1) * S.card

lemma interpolate {R s N M q : ℕ} (hM : M ≤ N) (hq : 8 ≤ q)
    (hcover : R ≤ (N / M + 1) * s) (hs : s * q ^ 3 ≤ M) :
    R * (2 * q) ^ 2 ≤ N := by
  have hb : R * q ^ 3 ≤ 2 * N := calc
    R * q ^ 3 ≤ ((N / M + 1) * s) * q ^ 3 := Nat.mul_le_mul_right _ hcover
    _ = (N / M + 1) * (s * q ^ 3) := Nat.mul_assoc _ _ _
    _ ≤ (N / M + 1) * M := Nat.mul_le_mul_left _ hs
    _ = N / M * M + M := by ring
    _ ≤ 2 * N := by have := Nat.div_mul_le_self N M; omega
  have h : R * (2 * q) ^ 2 * q ≤ N * q := calc
    R * (2 * q) ^ 2 * q = 4 * (R * q ^ 3) := by ring
    _ ≤ 4 * (2 * N) := Nat.mul_le_mul_left _ hb
    _ = N * 8 := by ring
    _ ≤ N * q := Nat.mul_le_mul_left _ hq
  exact Nat.le_of_mul_le_mul_right h (by omega)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H1 := by
  intro hsparse hblock
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hk3
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hsparse k hk hk3)
  let L := max J 3
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ L : ℕ) : ℕ)] with N hN
  let b := Nat.log 2 N
  let j := Nat.log 2 b
  let q := 2 ^ j
  let M := 2 ^ q
  have hb : 2 ^ L ≤ b := Nat.le_log_of_pow_le (by decide) hN
  have hj : L ≤ j := Nat.le_log_of_pow_le (by decide) hb
  have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hq : 8 ≤ q :=
    Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_right J 3).trans hj)
  have hsmall : q ≤ b := Nat.pow_log_le_self 2 hbpos.ne'
  have hM : M ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hsmall).trans
    (Nat.pow_log_le_self 2 hNpos.ne')
  obtain ⟨S, hS, hfree, hcover⟩ := hblock k M N hk3 (by dsimp [M]; positivity) hM
  have hcard := hJ j ((le_max_left J 3).trans hj) S hS hfree
  have hbound := interpolate hM hq hcover hcard
  have hbupper : b + 1 ≤ 2 * q := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) b
    simpa [q, j, pow_succ, Nat.mul_comm] using Nat.succ_le_of_lt h
  have hNupper : N ≤ 2 ^ (2 * q) :=
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) N).le.trans
      (Nat.pow_le_pow_right (by decide) hbupper)
  have hlog : log N ≤ (2 * q : ℝ) := calc
    log N ≤ log ((2 : ℝ) ^ (2 * q)) := by
      apply Real.log_le_log (by exact_mod_cast hNpos)
      exact_mod_cast hNupper
    _ = (2 * q : ℝ) * log 2 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (2 * q : ℝ) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = _ := mul_one _
  have hNtwo : 2 ≤ N := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := hM
  have hpos : 0 < log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [one_add_one_eq_two, Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
  calc
    (r k N : ℝ) * log N ^ 2 ≤ (r k N : ℝ) * (2 * q : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlog 2) (by positivity)
    _ ≤ N := by exact_mod_cast hbound

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2
