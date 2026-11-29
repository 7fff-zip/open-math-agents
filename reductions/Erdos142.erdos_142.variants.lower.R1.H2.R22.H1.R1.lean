import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22

-- Credit: @bennybuoy

/-!
A translate covering turns a set of density above the inverse square of the
logarithm into a coloring with at most the fourth power of the logarithm
many colors. Each color records one translation, so a monochromatic
progression pulls back with its common difference intact.

The coloring estimate follows by taking the largest color class in the
quantitative bound of OpenAI, Quasipolynomial Bounds for Arithmetic
Progressions, Theorem 1.1. The covering estimate is independent of
progressions. Sample the shifts independently from the first 2L naturals.
For each point of [1,L], exactly |T| shifts hit it. The expected number of
missed points is L times (1 - |T|/(2L)) to the power r.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1

open Filter Real

/-- A quantitative van der Waerden bound for a growing number of colors. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ L : ℕ in atTop,
    ∀ r : ℕ, (r : ℝ) ≤ (log (L : ℝ)) ^ 4 → ∀ χ : ℕ → Fin r,
      ∃ (a d : ℕ) (c : Fin r), 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 L ∧ χ (a + i * d) = c

/-- Some choice of r shifts leaves at most the exponential average bound uncovered. -/
def H2 : Prop :=
  ∀ (L t r : ℕ) (T : Finset ℕ), 0 < L → T ⊆ Finset.Ioc t (t + L) →
    ∃ b : Fin r → ℕ,
      (((Finset.Icc 1 L).filter (fun x ↦
        ¬ ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + b j)).card : ℝ) ≤
        L * exp (-((r : ℝ) * T.card / (2 * L)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22.H1 := by
  intro hcolor hcover k hk
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  have hlog : Tendsto (fun L : ℕ ↦ log (L : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcolor k hk, hlog.eventually_ge_atTop 5, eventually_ge_atTop 1]
    with L hmono hlarge hL
  intro t T hT hdense _ _
  let l := log (L : ℝ)
  change 5 ≤ l at hlarge
  have hl : 0 < l := by linarith
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : (L : ℝ) < l ^ 2 * T.card := by
    simpa [l, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num] using hdense
  let r := ⌈4 * l ^ 3⌉₊
  have hr : 4 * l ^ 3 ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) < 4 * l ^ 3 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hrpos : 0 < r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this
  have hcolors : (r : ℝ) ≤ l ^ 4 := by
    have hcube : 1 ≤ l ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (pow_nonneg hl.le 3)]
  obtain ⟨b, hb⟩ := hcover L t r T hL hT
  have hexp : l < (r : ℝ) * T.card / (2 * L) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg T.card)
    have hstrict := mul_lt_mul_of_pos_left hd (show 0 < 4 * l by positivity)
    nlinarith [mul_pos hl hLR]
  have hmiss : (L : ℝ) * exp (-((r : ℝ) * T.card / (2 * L))) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    simpa only [l, exp_log hLR] using exp_lt_exp.mpr hexp
  let missed := (Finset.Icc 1 L).filter (fun x ↦
    ¬ ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + b j)
  have hzero : missed.card < 1 := by exact_mod_cast hb.trans_lt hmiss
  have hall (x : ℕ) (hx : x ∈ Finset.Icc 1 L) :
      ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + b j := by
    by_contra hn
    have hmem : x ∈ missed := Finset.mem_filter.mpr ⟨hx, hn⟩
    have hpos : 0 < missed.card := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  classical
  let χ (x : ℕ) : Fin r :=
    if hx : x ∈ Finset.Icc 1 L then (hall x hx).choose else ⟨0, hrpos⟩
  obtain ⟨a, d, c, hdpos, hAP⟩ := hmono r hcolors χ
  have hpull (i : ℕ) (hi : i < k) : ∃ y ∈ T, y + L = t + (a + i * d) + b c := by
    obtain ⟨hx, hc⟩ := hAP i hi
    rw [← hc]
    simpa only [χ, dif_pos hx] using (hall (a + i * d) hx).choose_spec
  obtain ⟨y, _, hy⟩ := hpull 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hy
  refine ⟨y, d, hdpos, ?_⟩
  intro i hi
  obtain ⟨z, hz, heq⟩ := hpull i hi
  rwa [show y + i * d = z by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1
