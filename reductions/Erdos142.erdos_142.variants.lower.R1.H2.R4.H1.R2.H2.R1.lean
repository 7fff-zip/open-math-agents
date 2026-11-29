import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2

/-!
The translate-cover argument and covering hypothesis come from
Erdos142.erdos_142.variants.lower.R1.H2.R2. Giving each translate its own
color turns a monochromatic progression into a progression in the extremizer.
A fourth power of the logarithm in the color budget pays for the logarithm
in the covering threshold and leaves a cubic saving.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1

open Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4

/-- A fixed-length van der Waerden bound at a polylogarithmic number of colors. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

/-- A dense set covers the shifted interval with few translates. -/
def H2 : Prop :=
  ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (S.card : ℝ) →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b

lemma cover_budget {N m : ℕ} {L : ℝ} (hL : 0 < L)
    (hlarge : 2 * (N : ℝ) / L ^ 3 < m) :
    2 * (N : ℝ) * L < (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) * m := by
  have hceil : L ≤ ((⌈L⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil L]
  have hpow : L ^ 4 ≤ (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by
    push_cast at hceil ⊢
    exact pow_le_pow_left₀ hL.le hceil 4
  calc
    2 * (N : ℝ) * L < (m * L ^ 3) * L :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos hL 3)).1 hlarge) hL
    _ = L ^ 4 * m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2.H2 := by
  classical
  intro hramsey hcover k hk
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  filter_upwards [hramsey k hk, eventually_gt_atTop (1 : ℕ)] with N hmono hN
  have hL : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard, show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_ofNat]
  by_contra! hlarge
  let q := (⌈log (N : ℝ)⌉₊ + 1) ^ 4
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨shifts, hshifts⟩ := hcover N q S (by omega) hq hS (cover_budget hL hlarge)
  let color (x : ℕ) : Fin q :=
    if hx : x ∈ Finset.Icc 1 N then (hshifts x hx).choose else ⟨0, hq⟩
  have witness (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      ∃ b ∈ S, x + N = shifts (color x) + b := by
    simpa only [color, dif_pos hx] using (hshifts x hx).choose_spec
  obtain ⟨a, d, hd, hap⟩ := hmono color
  obtain ⟨b, _, hb⟩ := witness a (by simpa using (hap 0 (by omega)).1)
  apply no_positive_step (by omega : 1 < k) hfree
  refine ⟨b, d, hd, ?_⟩
  intro i hi
  obtain ⟨x, hx, heq⟩ := witness (a + i * d) (hap i hi).1
  rw [(hap i hi).2] at heq
  have hterm : b + i * d = x := by omega
  change b + i * d ∈ S
  rwa [hterm]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1
