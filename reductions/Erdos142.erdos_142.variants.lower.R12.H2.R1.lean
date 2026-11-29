import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12

/-!
At scale N, use a test set from the largest dyadic interval contained in
[1, N]. Translation averaging transfers its bound on progression-free density
to the whole interval at a cost of a factor of two. Half the logarithmic
exponent saving absorbs this cost for all sufficiently large N.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1

open Erdos142 Filter Real

/-- Average the intersections of a test set with the integer translates of an
extremal progression-free set. At most 2N shifts contribute, and each
intersection pulls back to a progression-free subset of the test set. -/
def H1 : Prop :=
  ∀ k N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    r k N * S.card ≤ 2 * N * Finset.maxAPFreeCard k S

/-- At dyadic scales it suffices to construct a single nonempty configuration
in which every progression-free subset occupies a small fraction. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ m) ∧ S.Nonempty ∧
      (Finset.maxAPFreeCard k S : ℝ) * (m : ℝ) ^ (1 + δ) ≤ S.card

lemma log_le_dyadic_index {N : ℕ} (hN : 8 ≤ N) :
    log (N : ℝ) ≤ (Nat.log 2 N : ℝ) := by
  let m := Nat.log 2 N
  have hm : 3 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsize : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    log (N : ℝ) ≤ log ((2 : ℝ) ^ (m + 1)) := log_le_log hpos hsize
    _ = ((m : ℝ) + 1) * log 2 := by rw [log_pow]; push_cast; rfl
    _ ≤ ((m : ℝ) + 1) * (3 / 4) := by
      gcongr
      linarith [log_two_lt_d9]
    _ ≤ m := by linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H2 := by
  rintro htransfer ⟨δ, hδ, hwitness⟩
  have hhalf : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hhalf, ?_⟩
  intro k hk hcomp
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hwitness k hk hcomp)
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 ^ m₀ : ℕ), eventually_ge_atTop (8 : ℕ),
    ((tendsto_rpow_atTop hhalf).comp hlog).eventually_ge_atTop 2] with N hNm hN htwo
  let m := Nat.log 2 N
  obtain ⟨S, hS, hne, hsmall⟩ := hm₀ m (Nat.le_log_of_pow_le (by decide) hNm)
  have hsub : S ⊆ Finset.Icc 1 N := hS.trans (Finset.Icc_subset_Icc_right
    (Nat.pow_log_le_self 2 (by omega : N ≠ 0)))
  have havg : (r k N : ℝ) * S.card ≤ 2 * (N : ℝ) * Finset.maxAPFreeCard k S := by
    exact_mod_cast htransfer k N S hsub
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale : 2 * log (N : ℝ) ^ (1 + δ / 2) ≤ (m : ℝ) ^ (1 + δ) := by
    calc
      _ ≤ log (N : ℝ) ^ (δ / 2) * log (N : ℝ) ^ (1 + δ / 2) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = log (N : ℝ) ^ (1 + δ) := by rw [← rpow_add hL]; congr 1; ring
      _ ≤ _ := rpow_le_rpow hL.le (log_le_dyadic_index hN) (by linarith)
  apply (le_div_iff₀ (rpow_pos_of_pos hL _)).2
  apply le_of_mul_le_mul_right (a := 2 * (S.card : ℝ)) _ (by positivity)
  calc
    _ = ((r k N : ℝ) * S.card) * (2 * log (N : ℝ) ^ (1 + δ / 2)) := by ring
    _ ≤ (2 * (N : ℝ) * Finset.maxAPFreeCard k S) * (m : ℝ) ^ (1 + δ) := by
      gcongr
    _ = 2 * (N : ℝ) * ((Finset.maxAPFreeCard k S : ℝ) * (m : ℝ) ^ (1 + δ)) := by ring
    _ ≤ 2 * (N : ℝ) * S.card := by gcongr
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1
