import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1

open Filter Real

-- Choosing the shifts independently leaves at most P exp(-r |A| / P)
-- points uncovered in expectation.
def H1 : Prop :=
  ∀ (P r : ℕ) [Fact P.Prime] (A : Finset (ZMod P)),
    (P : ℝ) * Real.log P < (r : ℝ) * A.card →
    ∃ s : Fin r → ZMod P, ∀ x : ZMod P, ∃ j, x + s j ∈ A

-- An interval Ramsey bound with a growing palette. A quasipolynomial
-- upper bound on the van der Waerden numbers suffices for this rate.
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
    (r : ℝ) ≤ (Real.log N) ^ 4 → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i < k, c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2.H3 := by
  intro hcover hramsey k hk
  refine ⟨1, one_pos, ?_⟩
  have hlog : Tendsto (fun P : ℕ ↦ Real.log (P : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hramsey k hk, hlog.eventually_ge_atTop 2] with P hmono hL
  intro inst A hfree _ _
  let L := Real.log (P : ℝ)
  change 2 ≤ L at hL
  have hLpos : 0 < L := by linarith
  change (A.card : ℝ) ≤ (P : ℝ) / L ^ ((1 : ℝ) + 1)
  rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  by_contra! hdense
  let r := ⌈L ^ 3⌉₊
  have hrlo : L ^ 3 ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) ≤ L ^ 4 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ L ^ 3 by positivity)
    have hcube : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith) 
    change (⌈L ^ 3⌉₊ : ℝ) ≤ L ^ 4
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L ^ 3 by positivity)]
  have hd := (div_lt_iff₀ (sq_pos_of_pos hLpos)).mp hdense
  have hcost : (P : ℝ) * L < (r : ℝ) * A.card := calc
    (P : ℝ) * L < (A.card * L ^ 2) * L := mul_lt_mul_of_pos_right hd hLpos
    _ = L ^ 3 * A.card := by ring
    _ ≤ r * (A.card : ℝ) := mul_le_mul_of_nonneg_right hrlo (Nat.cast_nonneg _)
  obtain ⟨s, hs⟩ := hcover P r A hcost
  classical
  let c : ℕ → Fin r := fun n ↦ (hs (n : ZMod P)).choose
  have hc (n : ℕ) : (n : ZMod P) + s (c n) ∈ A := (hs (n : ZMod P)).choose_spec
  obtain ⟨a, d, hdpos, hlast, heq⟩ := hmono r hrhi c
  have hdP : d < P := by
    have hm := Nat.mul_le_mul_right d (show 1 ≤ k - 1 by omega)
    omega
  have hne : (d : ZMod P) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hdP, ZMod.val_zero] at hv
    omega
  apply hfree
  refine ⟨(a : ZMod P) + s (c a), d, hne, fun i hi ↦ ?_⟩
  have hmem := hc (a + i * d)
  rw [heq i hi] at hmem
  push_cast at hmem
  simpa only [add_right_comm] using hmem

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1
