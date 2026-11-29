import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99
import Mathlib.NumberTheory.Bertrand

/-! Transfer a density bound from a prime cyclic group to an interval using Bertrand’s postulate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1

open Erdos142 Filter Real

/-- A cubic logarithmic density saving in cyclic groups of large prime order. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ B : Finset (ZMod p), (B : Set (ZMod p)).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (p : ℝ) / log (p : ℝ) ^ 3

/-- Below half the modulus, consecutive integer differences have unique residues.
Thus a modular progression in the image lifts, possibly in reverse order. -/
def H2 : Prop :=
  ∀ (k N p : ℕ), 3 ≤ k → 2 * N < p → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k →
      ((fun n : ℕ ↦ (n : ZMod p)) '' (A : Set ℕ)).IsAPOfLengthFree k

lemma interval_bound {k N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ b) : (r k N : ℝ) ≤ b := by
  have hnat : r k N ≤ ⌊b⌋₊ := by
    apply csSup_le'
    rintro m ⟨A, hA, hfree, rfl⟩
    exact Nat.le_floor (h A hA hfree)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hb)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99.H1 := by
  intro hcyclic hlift
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hmod
  obtain ⟨P, hP⟩ := eventually_atTop.1 (hcyclic k hk hmod)
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop P, eventually_gt_atTop (0 : ℕ),
    hlog.eventually (eventually_ge_atTop (4 : ℝ))] with N hNP hN hlarge
  change 4 ≤ log (N : ℝ) at hlarge
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hNp : N < p := by omega
  have hlogle : log (N : ℝ) ≤ log (p : ℝ) :=
    log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNp.le)
  have hlogpos : 0 < log (N : ℝ) := by linarith
  have hpLog : 0 < log (p : ℝ) := hlogpos.trans_le hlogle
  have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  norm_num only [one_add_one_eq_two, Real.rpow_two]
  apply interval_bound (by positivity)
  intro A hA hfree
  let B := A.image (fun n : ℕ ↦ (n : ZMod p))
  have hB : (B : Set (ZMod p)).IsAPOfLengthFree k := by
    simpa only [B, Finset.coe_image] using hlift k N p hk hlo A hA hfree
  have hcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy heq
    have hxlt := lt_of_le_of_lt (Finset.mem_Icc.mp (hA hx)).2 hNp
    have hylt := lt_of_le_of_lt (Finset.mem_Icc.mp (hA hy)).2 hNp
    simpa only [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] using
      congrArg ZMod.val heq
  rw [← hcard]
  calc
    (B.card : ℝ) ≤ (p : ℝ) / log (p : ℝ) ^ 3 := hP p (by omega) hp B hB
    _ ≤ (4 * (N : ℝ)) / log (N : ℝ) ^ 3 :=
      div_le_div₀ (by positivity) hp4 (by positivity) (by gcongr)
    _ ≤ (N : ℝ) / log (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (log (N : ℝ)) 2]
      nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) * log (N : ℝ) ^ 2 by positivity)
        (sub_nonneg.mpr hlarge)]

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1
