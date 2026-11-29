import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41

/-!
Average the extremal densities at the dyadic lengths indexed by m through 2m - 1.
Each density controls that at N by interval partitioning. The m terms supply the
first logarithmic power, and the moment weight supplies the additional power s.
Conversely, a logarithmic saving with exponent 1 + ε would imply summability
for every 0 < s < ε by comparison with the series of j raised to s - 1 - ε.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1

open Erdos142 Filter Real
open scoped Topology BigOperators

/-- A positive moment of the extremal densities on dyadic intervals is summable. -/
def H1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ k : ℕ, 11 ≤ k →
    Summable (fun j : ℕ ↦ (j : ℝ) ^ s * ((r k (2 ^ j) : ℝ) / 2 ^ j))

/-- Partition an interval into blocks of length M, including a possible short final block. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 11 ≤ k → 0 < M → M ≤ N →
    (r k N : ℝ) / N ≤ 2 * ((r k M : ℝ) / M)

lemma block_mass {k N m : ℕ} {s : ℝ} (hs : 0 < s) (hk : 11 ≤ k)
    (blocks : H2) (hscale : 2 ^ (2 * m) ≤ N)
    (hsum : Summable (fun j : ℕ ↦ (j : ℝ) ^ s * ((r k (2 ^ j) : ℝ) / 2 ^ j))) :
    (m : ℝ) ^ (1 + s) * ((r k N : ℝ) / N) ≤
      2 * ∑' i : ℕ, ((i + m : ℕ) : ℝ) ^ s * ((r k (2 ^ (i + m)) : ℝ) / 2 ^ (i + m)) := by
  let f (j : ℕ) := (j : ℝ) ^ s * ((r k (2 ^ j) : ℝ) / 2 ^ j)
  have hterm (i : ℕ) (hi : i ∈ Finset.range m) :
      (m : ℝ) ^ s * ((r k N : ℝ) / N) ≤ 2 * f (i + m) := by
    have hi' := Finset.mem_range.mp hi
    have hMN : 2 ^ (i + m) ≤ N :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hscale
    have hd := blocks k _ N hk (pow_pos (by decide) _) hMN
    push_cast at hd
    have hw : (m : ℝ) ^ s ≤ ((i + m : ℕ) : ℝ) ^ s :=
      rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_left m i) hs.le
    dsimp [f]
    calc
      _ ≤ ((i + m : ℕ) : ℝ) ^ s * (2 * ((r k (2 ^ (i + m)) : ℝ) / 2 ^ (i + m))) :=
        mul_le_mul hw hd (by positivity) (by positivity)
      _ = _ := by ring
  have hfin := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hfin
  have htail : Summable (fun i ↦ f (i + m)) := (summable_nat_add_iff m).mpr hsum
  have hbound := htail.sum_le_tsum (Finset.range m) (fun i _ ↦ by dsimp [f]; positivity)
  rw [rpow_add_of_nonneg (by positivity) (by positivity) hs.le, rpow_one, mul_assoc]
  exact hfin.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41.H2 := by
  rintro ⟨s, hs, series⟩ blocks
  refine ⟨s, hs, ?_⟩
  intro k hk
  let f (j : ℕ) := (j : ℝ) ^ s * ((r k (2 ^ j) : ℝ) / 2 ^ j)
  let C := (4 : ℝ) ^ (1 + s)
  have hC : 0 < C := by dsimp [C]; positivity
  have htail := (tendsto_sum_nat_add f).eventually
    (gt_mem_nhds (show 0 < 1 / (2 * C) by positivity))
  obtain ⟨B, hB⟩ := eventually_atTop.1 htail
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 * ((B : ℝ) + 2)),
    eventually_gt_atTop (0 : ℕ)] with N hL hN
  change 2 * ((B : ℝ) + 2) ≤ log (N : ℝ) at hL
  let m := ⌊log (N : ℝ) / 2⌋₊
  have hlow : (m : ℝ) ≤ log (N : ℝ) / 2 := Nat.floor_le (by linarith)
  have hhigh : log (N : ℝ) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : B ≤ m := by exact_mod_cast (show (B : ℝ) ≤ m by linarith)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hLpos : 0 < log (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hscale : 2 ^ (2 * m) ≤ N := by
    have hexp : (2 : ℝ) ^ (2 * m) ≤ (N : ℝ) := by
      apply (log_le_log_iff (by positivity) hNpos).mp
      rw [log_pow]
      push_cast
      have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast hexp
  have hmass := block_mass hs hk blocks hscale (series k hk)
  have hsmall : (∑' i : ℕ, f (i + m)) < 1 / (2 * C) := hB m hm
  have hprod : (m : ℝ) ^ (1 + s) * ((r k N : ℝ) / N) ≤ 1 / C := by
    change _ ≤ 2 * ∑' i : ℕ, f (i + m) at hmass
    calc
      _ ≤ _ := hmass
      _ ≤ 2 * (1 / (2 * C)) := by linarith
      _ = 1 / C := by ring
  have hcomp : log (N : ℝ) ^ (1 + s) ≤ C * (m : ℝ) ^ (1 + s) := by
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg m)]
    apply rpow_le_rpow hLpos.le _ (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) B]
  have hfinal : log (N : ℝ) ^ (1 + s) * ((r k N : ℝ) / N) ≤ 1 := calc
    _ ≤ (C * (m : ℝ) ^ (1 + s)) * ((r k N : ℝ) / N) :=
      mul_le_mul_of_nonneg_right hcomp (by positivity)
    _ = C * ((m : ℝ) ^ (1 + s) * ((r k N : ℝ) / N)) := by ring
    _ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left hprod hC.le
    _ = 1 := by field_simp
  rw [← mul_div_assoc, div_le_iff₀ hNpos, one_mul] at hfinal
  apply (le_div_iff₀ (rpow_pos_of_pos hLpos _)).mpr
  simpa only [mul_comm] using hfinal

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1
