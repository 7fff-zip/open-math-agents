import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22

/-!
Partition into four equal intervals makes the normalized extremal sizes at powers
of four nonincreasing. If they are summable, their sum from half the exponent
to the exponent tends to zero, forcing the density times the exponent to vanish.
Monotonicity of the extremal size interpolates this estimate to every length.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- The normalized extremal sizes have finite sum along the powers of four. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)

/-- Partitioning a long interval into four translates bounds its extremal size. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → r k (4 * N) ≤ 4 * r k N

-- The monotonicity and interpolation arguments follow reduction R2.
lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

lemma maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

lemma tendsto_nat_mul_of_antitone_summable {d : ℕ → ℝ}
    (hanti : Antitone d) (hpos : ∀ n, 0 ≤ d n) (hsum : Summable d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * d n) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun n hn ↦ ?_⟩
    omega
  have hblock : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Ico (n / 2) n, d i) atTop (𝓝 0) := by
    have h := hsum.tendsto_sum_tsum_nat
    simpa [Function.comp_def, Finset.sum_Ico_eq_sub d (Nat.div_le_self _ _)]
      using h.sub (h.comp hhalf)
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _))
    (fun n ↦ ?_) (by simpa using hblock.const_mul 2)
  have hcard : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  calc
    (n : ℝ) * d n ≤ (2 * ((n - n / 2 : ℕ) : ℝ)) * d n :=
      mul_le_mul_of_nonneg_right hcard (hpos _)
    _ = 2 * (∑ _i ∈ Finset.Ico (n / 2) n, d n) := by simp [Nat.card_Ico, mul_assoc]
    _ ≤ 2 * (∑ i ∈ Finset.Ico (n / 2) n, d i) := by
      gcongr with i hi
      exact hanti (Finset.mem_Ico.mp hi).2.le

/-- A logarithmically weighted estimate along powers of four controls every interval length. -/
lemma littleO_of_powers_of_four (f : ℕ → ℕ) (hmono : Monotone f)
    (hd : Tendsto (fun j : ℕ ↦ (j : ℝ) * ((f (4^j) : ℝ) / 4^j)) atTop (𝓝 0)) :
    (fun N ↦ (f N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log N) := by
  rw [isLittleO_iff]
  intro ε hε
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have hconst : 0 < ε / (4 * log 4) := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hconst))
  filter_upwards [eventually_ge_atTop (4^J), eventually_gt_atTop (1 : ℕ)] with N hlarge hN
  let m := Nat.log 4 N + 1
  have hm : J ≤ m := (Nat.le_log_of_pow_le (by decide) hlarge).trans (Nat.le_succ _)
  have hdy := (hJ m hm).le
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNlog : 0 < log N := log_pos (by exact_mod_cast hN)
  have hupper : N ≤ 4^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N).le
  have hupperR : (N : ℝ) ≤ (4 : ℝ)^m := by exact_mod_cast hupper
  have hceil : (4 : ℝ)^m ≤ 4 * N := by
    have hfloor := Nat.pow_log_le_self 4 (by omega : N ≠ 0)
    dsimp [m]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast hfloor
  have hfn : (f N : ℝ) ≤ (f (4^m) : ℝ) := by exact_mod_cast hmono hupper
  have hlogN : log N ≤ (m : ℝ) * log 4 := by
    simpa only [log_pow] using log_le_log hNpos hupperR
  have hpos : 0 < (4 : ℝ)^m := by positivity
  have hscale : 0 < 4 * log 4 := by positivity
  change (m : ℝ) * ((f (4^m) : ℝ) / 4^m) ≤ ε / (4 * log 4) at hdy
  rw [← mul_div_assoc] at hdy
  have hproduct := (div_le_div_iff₀ hpos hscale).mp hdy
  have hcap : (f (4^m) : ℝ) * ((m : ℝ) * log 4) ≤ ε * N := by
    nlinarith only [hproduct, mul_le_mul_of_nonneg_left hceil hε.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  apply (le_div_iff₀ hNlog).mpr
  calc
    (f N : ℝ) * log N ≤ (f (4^m) : ℝ) * ((m : ℝ) * log 4) := by gcongr
    _ ≤ ε * N := hcap

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22.H1 := by
  intro hsum hfour k hk
  have hanti : Antitone (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
    apply antitone_nat_of_succ_le
    intro j
    have h : (r k (4 * 4 ^ j) : ℝ) ≤ 4 * (r k (4 ^ j) : ℝ) := by
      exact_mod_cast hfour k (4 ^ j) hk
    simp only [pow_succ']
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4 : ℝ) ^ j)]
  exact littleO_of_powers_of_four (r k) (maxCard_monotone k)
    (tendsto_nat_mul_of_antitone_summable hanti (fun _ ↦ by positivity) (hsum k hk))

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3
