import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50

/-! Covering the interval by translates turns a dense progression-free set into
a coloring with few colors. A monochromatic progression then translates back
into the original set with its common difference preserved. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1

open Erdos142 Filter Finset Real

/-- The coloring estimate in section 1.4 of Quasipolynomial Bounds for
Arithmetic Progressions implies this threshold for each fixed length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 4 = 2 ∨ k % 4 = 3 → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ log (N : ℝ) ^ 4 → ∀ color : ℕ → Fin q,
      ∃ i a d, 0 < d ∧ ∀ j < k,
        a + j * d ∈ Icc 1 N ∧ color (a + j * d) = i

/-- Cover the interval by translates of a given nonempty subset. Assigning each
point to a covering translate gives a coloring whose classes translate into A.
Among the 2N-1 possible shifts, each point occurs in exactly A.card translates.
Thus a greedy shift covers at least the fraction A.card / (2N-1) of the points
still uncovered at each round. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (color : ℕ → Fin q),
      (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∀ i, ∃ u v : ℕ, ∀ x ∈ Icc 1 N, color x = i → ∃ y ∈ A, x + u = y + v

lemma excludes_progression {A : Finset ℕ} {k a d : ℕ} (hk : 3 ≤ k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hm : ∀ j < k, a + j * d ∈ A) : False := by
  let T := (range k).image fun j => a + j * d
  have hc : ENat.card (T : Set ℕ) = k := by
    simp [T, card_image_of_injective _ fun u v (h : a + u * d = a + v * d) => by
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)]
  have hle := hf T (fun z hz => by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact hm j (mem_range.mp hj)) ⟨a, d, hc, by ext; simp [T, Nat.cast_lt]⟩
  norm_cast at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50.H2 := by
  intro hRamsey hCover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRamsey k hk hres, hCover, hlog.eventually_ge_atTop 4]
    with N hmono hcover hlarge
  let L := log (N : ℝ)
  have hL : 4 ≤ L := hlarge
  have hpos : 0 < L := by linarith
  obtain ⟨A, hA, hf, hcard⟩ : r k N ∈ _ := Nat.sSup_mem
    ⟨0, ∅, by simp, fun t ht h =>
      (Set.not_isAPOfLength_empty (by norm_cast; omega) ((by simpa using ht : t = ∅) ▸ h)).elim, rfl⟩
    ⟨N, by rintro _ ⟨S, hS, _, rfl⟩; exact (S.card_mono hS).trans (by simp)⟩
  rw [← hcard]
  change (A.card : ℝ) ≤ N / L ^ ((1 : ℝ) + 1)
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, rpow_natCast, le_div_iff₀ (sq_pos_of_pos hpos)]
  by_contra! hdense
  have hcardpos : 0 < (A.card : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg L)
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨q, color, hcost, hshift⟩ := hcover A hA (card_pos.mp (by exact_mod_cast hcardpos))
  have hq : (q : ℝ) ≤ L ^ 4 := by
    apply le_of_mul_le_mul_right _ hcardpos
    calc
      (q : ℝ) * A.card ≤ 4 * N * L := hcost
      _ ≤ 4 * ((A.card : ℝ) * L ^ 2) * L := by gcongr
      _ ≤ L * ((A.card : ℝ) * L ^ 2) * L := by gcongr
      _ = L ^ 4 * A.card := by ring
  obtain ⟨i, a, d, hd, hap⟩ := hmono q hq color
  obtain ⟨u, v, hshift⟩ := hshift i
  have hfirst := hap 0 (by omega)
  simp only [zero_mul, add_zero] at hfirst
  obtain ⟨b, _, hb⟩ := hshift a hfirst.1 hfirst.2
  apply excludes_progression hk hf hd (a := b)
  intro j hj
  obtain ⟨y, hy, heq⟩ := hshift _ (hap j hj).1 (hap j hj).2
  rwa [show b + j * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1
