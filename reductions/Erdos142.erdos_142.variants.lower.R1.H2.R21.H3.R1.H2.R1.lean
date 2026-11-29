import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1

/-! A cover by integer translates assigns each point a shift as its color.
A monochromatic progression then translates intact into the original set. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1

open Filter Real

/-- Cover an interval by translates of a nonempty subset. For each uncovered
point there are exactly as many possible shifts as there are elements of R,
among fewer than 2N shifts. Greedily selecting a shift therefore covers a
fraction at least |R|/(2N) of the remaining points at every iteration. -/
def H1 : Prop :=
  ∀ (N : ℕ) (R : Finset ℕ), R ⊆ Finset.Icc 1 N → R.Nonempty →
    ∃ S : Finset ℤ, S.card * R.card ≤ 4 * N * (Nat.log 2 N + 1) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ s ∈ S, ∃ y ∈ R, (y : ℤ) = x + s

/-- A quantitative multicolor van der Waerden bound at dyadic scales.
The quasipolynomial progression bound applied to the largest color class
suffices, since that class has density at least the reciprocal of t^7. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ t : ℕ in atTop, ∀ f : ℕ → ℤ,
    ((Finset.Icc 1 (2 ^ t)).image f).card ≤ t ^ 7 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 (2 ^ t) ∧ f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1.H2 := by
  classical
  intro cover ramsey m hm
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (ramsey (2 * m) (by omega))
  filter_upwards [eventually_ge_atTop (2 ^ (max t₀ 256) : ℕ)] with N hN
  intro R hR hdense _
  let t := Nat.log 2 N
  have ht : max t₀ 256 ≤ t := Nat.le_log_of_pow_le (by decide) hN
  have ht₁ : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : 256 ≤ t := (le_max_right _ _).trans ht
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hdy : 2 ^ t ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hnext : N < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hn : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlog : log (N : ℝ) ≤ (t : ℝ) + 1 := calc
    _ ≤ log ((2 : ℝ) ^ (t + 1)) := log_le_log hn (by exact_mod_cast hnext.le)
    _ = ((t : ℝ) + 1) * log 2 := by rw [log_pow]; push_cast; ring
    _ ≤ _ := by
      have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (t : ℝ) + 1)
  have hlog₀ : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hNpos)
  have hr : 0 < R.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hdense
    linarith
  obtain ⟨S, hsize, hcover⟩ := cover N R hR (Finset.card_pos.mp hr)
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast hr
  have hsize' : (S.card : ℝ) * R.card ≤ 4 * (N : ℝ) * (t + 1) := by exact_mod_cast hsize
  have hbound : (S.card : ℝ) ≤ 4 * ((t : ℝ) + 1) ^ 6 := by
    apply (le_of_mul_le_mul_right · hRpos)
    calc
      _ ≤ 4 * (N : ℝ) * (t + 1) := hsize'
      _ ≤ 4 * ((R.card : ℝ) * log N ^ 5) * (t + 1) := by gcongr
      _ ≤ 4 * ((R.card : ℝ) * ((t : ℝ) + 1) ^ 5) * (t + 1) := by gcongr
      _ = _ := by ring
  have hcolors : S.card ≤ t ^ 7 := calc
    _ ≤ 4 * (t + 1) ^ 6 := by exact_mod_cast hbound
    _ ≤ 4 * (2 * t) ^ 6 := by gcongr; omega
    _ = 256 * t ^ 6 := by ring
    _ ≤ t * t ^ 6 := Nat.mul_le_mul_right _ ht₂
    _ = _ := by ring
  let f (x : ℕ) : ℤ :=
    if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else 0
  have hf {x : ℕ} (hx : x ∈ Finset.Icc 1 N) :
      f x ∈ S ∧ ∃ y ∈ R, (y : ℤ) = x + f x := by
    simpa only [f, dif_pos hx] using (hcover x hx).choose_spec
  have hsub : Finset.Icc 1 (2 ^ t) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hdy
  have himg : (Finset.Icc 1 (2 ^ t)).image f ⊆ S := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact (hf (hsub hx)).1
  obtain ⟨a, d, hd, hmono⟩ := ht₀ t ht₁ f ((Finset.card_le_card himg).trans hcolors)
  have ha : a ∈ Finset.Icc 1 N := hsub (by simpa using (hmono 0 (by omega)).1)
  obtain ⟨b, _, hb⟩ := (hf ha).2
  left
  refine ⟨b, d, hd, fun i hi ↦ ?_⟩
  obtain ⟨hx, heq⟩ := hmono i hi
  obtain ⟨y, hy, hy'⟩ := (hf (hsub hx)).2
  rw [heq] at hy'
  have hterm : (y : ℤ) = ((b + i * d : ℕ) : ℤ) := by
    push_cast at hy' ⊢
    linarith
  rwa [show b + i * d = y by exact_mod_cast hterm.symm]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1
