import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2

/-! A translate-cover reduction to the four-term van der Waerden number. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R2

-- Quasipolynomial multicolor van der Waerden bound for four terms.
def H1 : Prop :=
  ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ ∀ (N r : ℕ) (f : ℕ → Fin r),
    2 ≤ N → C * Real.log (2 * (r : ℝ)) ^ B < Real.log N →
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 3 * d ≤ N ∧
      ∀ i < 4, f (a + i * d) = f a

-- A logarithmic translate cover of an interval by copies of an arbitrary set.
-- The color of each point selects a translate containing it.
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    ∃ (r : ℕ) (f : ℕ → Fin r) (t : Fin r → ℤ),
      (r : ℝ) ≤ (2 * N / (S.card : ℝ)) * (2 * (1 + Real.log N)) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ s ∈ S, (s : ℤ) = (x : ℤ) + t (f x)

lemma absorb_log {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x y : ℝ, Real.log 2 ≤ x → 0 ≤ y →
      A * x ^ B ≤ y → C * (x + Real.log (4 * (1 + y))) ^ B < y := by
  let e := 1 / (2 * B)
  have he : 0 < e := by dsimp [e]; positivity
  let K := C * (2 / e) ^ B * 8 ^ (1 / 2 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlB := Real.rpow_pos_of_pos hl B
  let A := 1 + C * 2 ^ B + (1 + K ^ 2) / (Real.log 2) ^ B
  have hC2 : 0 < C * (2 : ℝ) ^ B := by positivity
  have hfrac : 0 < (1 + K ^ 2) / (Real.log 2) ^ B := by positivity
  refine ⟨A, by dsimp [A]; linarith, ?_⟩
  intro x y hx hy hxy
  have hxpos := hl.trans_le hx
  have hxB := Real.rpow_pos_of_pos hxpos B
  have hsmall : 1 + K ^ 2 ≤ y := by
    have h := Real.rpow_le_rpow hl.le hx (by linarith : 0 ≤ B)
    have h' := mul_le_mul_of_nonneg_left h hfrac.le
    rw [div_mul_cancel₀ _ hlB.ne'] at h'
    have h'' := mul_le_mul_of_nonneg_right (show (1 + K ^ 2) / (Real.log 2) ^ B ≤ A by
      dsimp [A]; linarith) hxB.le
    linarith
  have hy1 : 1 ≤ y := by nlinarith [sq_nonneg K]
  let z := Real.log (4 * (1 + y))
  have hz : 0 ≤ z := Real.log_nonneg (by linarith)
  by_cases hzx : z ≤ x
  · have h := Real.rpow_le_rpow (add_nonneg hxpos.le hz) (show x + z ≤ 2 * x by linarith)
        (by linarith : 0 ≤ B)
    rw [Real.mul_rpow (by norm_num) hxpos.le] at h
    have h' := mul_lt_mul_of_pos_right (show C * 2 ^ B < A by dsimp [A]; linarith) hxB
    calc
      C * (x + z) ^ B ≤ C * (2 ^ B * x ^ B) := mul_le_mul_of_nonneg_left h (by linarith)
      _ < A * x ^ B := by linarith
      _ ≤ y := hxy
  · have hlog : z ≤ (8 * y) ^ e / e := by
      apply (Real.log_le_rpow_div (by linarith : 0 ≤ 4 * (1 + y)) he).trans
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) he.le) he.le
    have hbase : x + z ≤ (2 / e) * (8 * y) ^ e := by
      calc
        x + z ≤ 2 * ((8 * y) ^ e / e) := by linarith
        _ = (2 / e) * (8 * y) ^ e := by ring
    have hp := Real.rpow_le_rpow (add_nonneg hxpos.le hz) hbase (by linarith : 0 ≤ B)
    have heB : e * B = 1 / 2 := by dsimp [e]; field_simp
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      heB, Real.mul_rpow (by norm_num) hy] at hp
    have hroot := Real.sqrt_nonneg y
    rw [← Real.sqrt_eq_rpow] at hp
    have hroot2 := Real.sq_sqrt hy
    have hlt : K < Real.sqrt y := by
      by_contra! h
      have hsq := mul_self_le_mul_self hroot h
      nlinarith
    have hstrict : K * Real.sqrt y < y := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < Real.sqrt y by linarith)]
    calc
      C * (x + z) ^ B ≤ C * ((2 / e) ^ B * (Real.sqrt 8 * y ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (by linarith)
      _ = K * Real.sqrt y := by dsimp [K]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
      _ < y := hstrict

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2.H1 := by
  rintro ⟨C, B, hC, hB, hmono⟩ hcover
  obtain ⟨A, hA, hcost⟩ := absorb_log hC hB
  refine ⟨A, B, 1, hA, hB, by norm_num, ?_⟩
  intro N S hN hS hfree hpos hsize
  obtain ⟨r, f, t, hr, ht⟩ := hcover N S hN hS hpos
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hSr : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hcard : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
  let q : ℝ := 2 * N / (S.card : ℝ)
  have hq : 2 ≤ q := (le_div_iff₀ hSr).mpr (by linarith)
  have hy := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)
  have hsum := hcost (Real.log q) (Real.log N) (Real.log_le_log (by norm_num) hq) hy
    ((Real.le_log_iff_exp_le (by linarith)).mpr hsize)
  have hrpos : 0 < r := (f 0).isLt |> lt_of_le_of_lt (Nat.zero_le _)
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have hlog := Real.log_le_log (by positivity : 0 < 2 * (r : ℝ))
    (show 2 * (r : ℝ) ≤ q * (4 * (1 + Real.log N)) by change (r : ℝ) ≤ q * _ at hr; linarith)
  rw [Real.log_mul (by linarith : q ≠ 0) (by positivity)] at hlog
  have hpow := Real.rpow_le_rpow (Real.log_nonneg (by linarith : 1 ≤ 2 * (r : ℝ)))
    hlog (by linarith : 0 ≤ B)
  obtain ⟨a, d, ha, hd, hend, hf⟩ := hmono N r f hN
    ((mul_le_mul_of_nonneg_left hpow (by linarith)).trans_lt hsum)
  obtain ⟨s, hs, hsa⟩ := ht a (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
  exfalso
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R6.apFree_iff (by decide : 1 < 4)).mp hfree
  refine ⟨s, d, hd, ?_⟩
  intro i hi
  have hle := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
  obtain ⟨u, hu, heq⟩ := ht (a + i * d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hf i hi] at heq
  push_cast at heq
  have hui : u = s + i * d := by exact_mod_cast (show (u : ℤ) = s + (i : ℤ) * d by omega)
  simpa [← hui] using hu

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R2
