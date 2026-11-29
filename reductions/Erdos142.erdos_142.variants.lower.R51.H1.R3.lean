import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! A cover by translates converts a large progression-free set into a coloring
with no monochromatic progression of the same length. -/
-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3

open Erdos142 Filter Real

/-- A quantitative van der Waerden estimate for the specified lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ log (N : ℝ) ^ 4 →
      ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

/-- Translate covering estimate. Sampling shifts from a range of size 2N
gives a cover with O(N log N / |A|) translates by the union bound. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
        ∃ j : Fin q, ∃ y ∈ A, x + N = y + t j

/-- The range-image construction follows the AP criterion of
@mucoucah in the R3 reduction of the lower variant. -/
lemma excludes_progression {A : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k) {a d : ℕ} (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hinj : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hf _ hsub ⟨a, d, by simp [hcard], hT⟩)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H1 := by
  classical
  intro hRamsey hCover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRamsey k hk hres, hCover, hlog.eventually_ge_atTop 4,
    eventually_ge_atTop (1 : ℕ)] with N hR hC hL hN
  change 4 ≤ log (N : ℝ) at hL
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  have hpos : 0 < log (N : ℝ) := by linarith
  apply le_trans (Nat.cast_le.mpr (show r k N ≤ ⌊(N : ℝ) / log (N : ℝ) ^ 2⌋₊ from ?_))
    (Nat.floor_le (by positivity))
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨A, hA, hf, rfl⟩
  apply Nat.le_floor
  by_contra! hlarge
  have hApos : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) hlarge
  obtain ⟨q, hbudget, t, ht⟩ := hC A hA (Finset.card_pos.mp (by exact_mod_cast hApos))
  have hq : (q : ℝ) ≤ log (N : ℝ) ^ 4 := by
    have hmass := (div_lt_iff₀ (sq_pos_of_pos hpos)).mp hlarge
    apply (le_of_mul_le_mul_right _ hApos)
    calc
      (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) := hbudget
      _ ≤ (N : ℝ) * log (N : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) * log (N : ℝ) by positivity)
          (sub_nonneg.mpr hL)]
      _ ≤ log (N : ℝ) ^ 4 * A.card := by
        nlinarith [mul_le_mul_of_nonneg_right hmass.le (sq_nonneg (log (N : ℝ)))]
  have hone : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  let c (x : ℕ) : Fin q := if hx : x ∈ Finset.Icc 1 N then (ht x hx).choose
    else (ht 1 hone).choose
  have hcolor (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      ∃ y ∈ A, x + N = y + t (c x) := by
    simpa only [c, dif_pos hx] using (ht x hx).choose_spec
  obtain ⟨a, d, hd, hmono⟩ := hR q hq c
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := hcolor a ha
  exfalso
  apply excludes_progression (by omega : 1 < k) hf hd (a := b)
  intro i hi
  obtain ⟨hx, hc⟩ := hmono i hi
  obtain ⟨y, hy, he⟩ := hcolor _ hx
  rw [hc] at he
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3
