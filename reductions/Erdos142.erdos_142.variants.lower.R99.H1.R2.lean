import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99

/-! Weighted reciprocal mass and translation averaging for progression-free sets. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2

open Erdos142 Filter Real

/-- A uniform bound for the logarithmically weighted reciprocal mass of a
progression-free set. The quantitative bound in Quasipolynomial Bounds for
Arithmetic Progressions gives this by summing over dyadic intervals:
the j-th interval contributes at most a constant times
j^2 * exp (-c * j^δ), with c and δ depending on the length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∃ C : ℝ, ∀ B : Finset ℕ,
    (B : Set ℕ).IsAPOfLengthFree k → (∑ n ∈ B, (log (n : ℝ)) ^ 2 / n) ≤ C

/-- Weighted translation averaging on an interval. Among the at most 2N-1
differences between two points of the interval, one translate of A captures
at least the average mass of the test weight. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ (s t : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      A.card * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * ∑ b ∈ B, w b

-- The progression dictionary and extremizer argument are from lower.R3 (@mucoucah).
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma free_of_translated_subset {k s t : ℕ} {A B : Finset ℕ} (hk : 1 < k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k)
    (hshift : ∀ b ∈ B, ∃ a ∈ A, b + s = a + t) :
    (B : Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff hk).2
  rintro ⟨b, d, hd, hterms⟩
  have hb : b ∈ B := by simpa using hterms 0 (by omega)
  obtain ⟨a, _, ha⟩ := hshift b hb
  apply (apFree_iff hk).1 hfree
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  obtain ⟨x, hx, heq⟩ := hshift _ (hterms i hi)
  have : a + i * d = x := by omega
  rw [this]
  exact hx

/-- A one-step comparison for the increments of the cube of the logarithm. -/
lemma log_cube_step {x : ℝ} (hx : 1 ≤ x) :
    (log (x + 1)) ^ 3 - (log x) ^ 3 ≤ 6 * (log (x + 1)) ^ 2 / (x + 1) := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < x + 1 := by linarith
  have hmono : log x ≤ log (x + 1) := log_le_log hxpos (by linarith)
  have hxlog := log_nonneg hx
  have hylog := hxlog.trans hmono
  have hdiff : log (x + 1) - log x ≤ 2 / (x + 1) := calc
    _ = log ((x + 1) / x) := (log_div hypos.ne' hxpos.ne').symm
    _ ≤ (x + 1) / x - 1 := log_le_sub_one_of_pos (div_pos hypos hxpos)
    _ ≤ _ := by
      field_simp [hxpos.ne', hypos.ne']
      nlinarith
  have hquad : (log (x + 1)) ^ 2 + log x * log (x + 1) + (log x) ^ 2 ≤
      3 * (log (x + 1)) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hmono hylog, pow_le_pow_left₀ hxlog hmono 2]
  calc
    _ = (log (x + 1) - log x) *
        ((log (x + 1)) ^ 2 + log x * log (x + 1) + (log x) ^ 2) := by ring
    _ ≤ (2 / (x + 1)) * (3 * (log (x + 1)) ^ 2) :=
      mul_le_mul hdiff hquad (by positivity) (by positivity)
    _ = _ := by ring

lemma log_cube_le_sum (N : ℕ) :
    (log (N : ℝ)) ^ 3 ≤ 6 * ∑ n ∈ Finset.Icc 1 N, (log (n : ℝ)) ^ 2 / n := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst N
      simp
    have hstep := log_cube_step (x := (N : ℝ)) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    push_cast
    rw [mul_div_assoc] at hstep
    rw [mul_add]
    exact (sub_le_iff_le_add'.mp hstep).trans (add_le_add_left ih _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99.H1 := by
  intro hmass havg
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hmod
  obtain ⟨C, hC⟩ := hmass k hk hmod
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_gt_atTop (max (12 * C) 0)),
    eventually_gt_atTop (0 : ℕ)] with N hlarge hN
  have hpos : 0 < log (N : ℝ) := (le_max_right _ _).trans_lt hlarge
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by omega : 1 < k) N
  obtain ⟨s, t, B, _, hshift, hweight⟩ :=
    havg N A hN hA (fun n ↦ (log (n : ℝ)) ^ 2 / n) (fun n ↦ by positivity)
  have hB := hC B (free_of_translated_subset (by omega) hfree hshift)
  have hcubic : (A.card : ℝ) * (log (N : ℝ)) ^ 3 ≤ (N : ℝ) * (12 * C) := calc
    _ ≤ A.card * (6 * ∑ n ∈ Finset.Icc 1 N, (log (n : ℝ)) ^ 2 / n) :=
      mul_le_mul_of_nonneg_left (log_cube_le_sum N) (by positivity)
    _ = 6 * (A.card * ∑ n ∈ Finset.Icc 1 N, (log (n : ℝ)) ^ 2 / n) := by ring
    _ ≤ 6 * ((2 * (N : ℝ)) * ∑ b ∈ B, (log (b : ℝ)) ^ 2 / b) := by linarith only [hweight]
    _ ≤ 6 * ((2 * (N : ℝ)) * C) := by gcongr
    _ = _ := by ring
  rw [hcard]
  norm_num
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (A.card : ℝ) * (log (N : ℝ)) ^ 3 := by ring
    _ ≤ (N : ℝ) * (12 * C) := hcubic
    _ ≤ (N : ℝ) * log (N : ℝ) :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlarge.le) (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2
