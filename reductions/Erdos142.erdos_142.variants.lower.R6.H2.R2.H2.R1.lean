import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2

/-!
A translate cover colors the interval so that each color class embeds into
the original set by translation. A monochromatic progression then gives a
progression in the set. The logarithmic cost of the cover is absorbed into
the quantitative multicolor bound by increasing the size threshold.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1

open Filter Real

/-- A quantitative multicolor van der Waerden bound, with the progression length fixed. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℝ, 1 ≤ B ∧
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ,
      (((Finset.Icc 1 N).image f).card : ℝ) < exp ((log N) ^ B⁻¹) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a

/-- Cover the interval by translates of a given set. Sampling shifts from
    the doubled interval hits each point with probability at least |S|/(2N). -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    ∃ T : Finset ℕ, (T.card : ℝ) ≤ (2 * N / (S.card : ℝ)) * (1 + log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ s ∈ S, x + t = N + s

lemma coloring_of_cover {N : ℕ} {T S : Finset ℕ}
    (h : ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ s ∈ S, x + t = N + s) :
    ∃ f : ℕ → ℕ, ((Finset.Icc 1 N).image f).card ≤ T.card ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ s ∈ S, x + f x = N + s := by
  classical
  let f (x : ℕ) := if hx : x ∈ Finset.Icc 1 N then (h x hx).choose else 0
  have hf (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      f x ∈ T ∧ ∃ s ∈ S, x + f x = N + s := by
    simpa only [f, dif_pos hx] using (h x hx).choose_spec
  exact ⟨f, Finset.card_le_card (Finset.image_subset_iff.mpr fun x hx => (hf x hx).1),
    fun x hx => (hf x hx).2⟩

lemma log_cover_cost {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, log (1 + log N) ≤ (log N) ^ e / 2 := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_atTop he).bound (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [ht.eventually h, ht.eventually_ge_atTop 2] with N hN htwo
  let x : ℝ := log N
  change 2 ≤ x at htwo
  have hx : 0 < x := by linarith
  change ‖log x‖ ≤ 1 / 4 * ‖x ^ e‖ at hN
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)),
    Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx.le _)] at hN
  have hb : 1 + x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  have hl := log_le_log (show 0 < 1 + x by linarith) hb
  rw [log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  change log (1 + x) ≤ x ^ e / 2
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2.H2 := by
  intro ramsey cover k hk
  obtain ⟨B, hB, hr⟩ := ramsey k hk
  have hBpos : 0 < B := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hr.and (log_cover_cost (inv_pos.mpr hBpos)))
  let A : ℝ := max (max 1 ((4 : ℝ) ^ B)) ((T : ℝ) / (log 2) ^ B)
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨A, B, 1, hA, hB, by norm_num, ?_⟩
  intro N S hN hsub hfree hcard hsize
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hcard
  have hsn : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 N)
  let q : ℝ := 2 * N / (S.card : ℝ)
  have hq : 2 ≤ q := (le_div_iff₀ hs).mpr (by linarith)
  have hqpos : 0 < q := by linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlq : log 2 ≤ log q := log_le_log (by norm_num) hq
  have hp : 0 < log q := hl2.trans_le hlq
  have hbound : A * (log q) ^ B ≤ log N := (le_log_iff_exp_le hn).mpr hsize
  have hlarge : T ≤ N := by
    have hbase : (T : ℝ) ≤ A * (log 2) ^ B :=
      (div_le_iff₀ (rpow_pos_of_pos hl2 B)).mp (le_max_right _ _)
    have hpow := rpow_le_rpow hl2.le hlq hBpos.le
    have hle := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A by linarith)
    exact_mod_cast (hbase.trans (hle.trans (hbound.trans (log_le_self hn.le))))
  obtain ⟨hRamsey, hcost⟩ := hT N hlarge
  have hlogN : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hgain : 4 * log q ≤ (log N) ^ B⁻¹ := by
    apply (le_rpow_inv_iff_of_pos (by positivity) hlogN hBpos).mpr
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hp.le]
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (rpow_nonneg hp.le B)).trans hbound
  obtain ⟨U, hU, hcover⟩ := cover N S hN hsub hcard
  obtain ⟨f, hf, hshift⟩ := coloring_of_cover hcover
  have hfsmall : (((Finset.Icc 1 N).image f).card : ℝ) < exp ((log N) ^ B⁻¹) := by
    have hc : (U.card : ℝ) ≤ q * (1 + log N) := hU
    have hl : log (q * (1 + log N)) < (log N) ^ B⁻¹ := by
      rw [log_mul hqpos.ne' (by positivity)]
      linarith
    exact (show (((Finset.Icc 1 N).image f).card : ℝ) ≤ U.card by exact_mod_cast hf).trans_lt
      (hc.trans_lt ((log_lt_iff_lt_exp (by positivity)).mp hl))
  obtain ⟨a, d, hd, hmono⟩ := hRamsey f hfsmall
  obtain ⟨s, -, hstart⟩ := hshift a (by simpa using (hmono 0 (by omega)).1)
  exfalso
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R6.apFree_iff (by omega)).mp hfree
  refine ⟨s, d, hd, ?_⟩
  intro i hi
  obtain ⟨hx, hcolor⟩ := hmono i hi
  obtain ⟨y, hy, hxy⟩ := hshift _ hx
  rw [hcolor] at hxy
  have heq : s + i * d = y := by omega
  rw [heq]
  exact hy

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1
