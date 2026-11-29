import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Average the reciprocal weight on the interval from M + 1 to N over shifts
of a progression-free set S. Each intersection is still progression-free,
so a uniform harmonic tail bound controls its mass. The weight available
for the average grows like log N for every fixed M.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2

open Asymptotics Erdos142 Filter Real

/-- Uniform harmonic tails over finite progression-free sets, as in the
harmonic tails corollary of Quasipolynomial Bounds for Arithmetic Progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ T : Finset ℕ,
    (∀ m ∈ T, M < m) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) →
    ∑ m ∈ T, (m : ℝ)⁻¹ ≤ ε

/-- Weighted averaging over translates. Group the pairs in S × W by their
integer difference. There are at most 2N differences, and each fiber is
identified with a subset of W that translates into S. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ), 0 < N →
    S ⊆ Finset.Icc 1 N → W ⊆ Finset.Icc 1 N → (∀ m ∈ W, 0 ≤ w m) →
    ∃ (T : Finset ℕ) (b c : ℕ), T ⊆ W ∧
      (∀ m ∈ T, ∃ x ∈ S, m + b = x + c) ∧
      S.card * (∑ m ∈ W, w m) ≤ 2 * (N : ℝ) * (∑ m ∈ T, w m)

lemma no_progression {S : Finset ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hmem⟩
  let P := (Finset.range k).image fun i => a + i * d
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hsub : (P : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [P]
  have h := hf _ hsub hap
  exact (show ¬ k ≤ 1 by omega) (by exact_mod_cast h)

lemma free_of_translate {S T : Finset ℕ} {b c k : ℕ} (hk : 3 ≤ k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k)
    (hmap : ∀ m ∈ T, ∃ x ∈ S, m + b = x + c) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T := by
  rintro ⟨a, d, hd, hi⟩
  have ha : a ∈ T := by simpa using hi 0 (by omega)
  obtain ⟨x, _, hx⟩ := hmap a ha
  apply no_progression hk hf
  refine ⟨x, d, hd, fun i hik => ?_⟩
  obtain ⟨y, hy, heq⟩ := hmap _ (hi i hik)
  have : x + i * d = y := by omega
  exact this ▸ hy

lemma log_le_twice_tail (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, log (N : ℝ) ≤ 2 * ∑ m ∈ Finset.Ioc M N, (m : ℝ)⁻¹ := by
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M, hlim.eventually_ge_atTop (2 * (harmonic M : ℝ))]
    with N hMN hlarge
  change 2 * (harmonic M : ℝ) ≤ log (N : ℝ) at hlarge
  have hfull : log (N : ℝ) ≤ (harmonic N : ℝ) := by
    simpa using log_le_harmonic_floor (N : ℝ) (by positivity)
  have hsplit : (harmonic N : ℝ) = harmonic M + ∑ m ∈ Finset.Ioc M N, (m : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [← Finset.sum_union]
    · congr 1
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro m hm hm'
      exact (Finset.mem_Ioc.mp hm').1.not_ge (Finset.mem_Icc.mp hm).2
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22.H1 := by
  intro htail havg k hk
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := htail k hk (ε / 4) (by positivity)
  filter_upwards [log_le_twice_tail M, eventually_gt_atTop (1 : ℕ)] with N hlog hN
  have hpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hW : Finset.Ioc M N ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨hMx, hxN⟩ := Finset.mem_Ioc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hxN⟩
  have hcard : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) * log N ≤ ε * N := by
    intro S hS hf
    obtain ⟨T, b, c, hT, hmap, hsum⟩ := havg N S _ (fun m => (m : ℝ)⁻¹)
      (by omega) hS hW (by intros; positivity)
    have ht := hM T (fun m hm => (Finset.mem_Ioc.mp (hT hm)).1)
      (free_of_translate hk hf hmap)
    have hlow := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (S.card : ℝ) by positivity)
    have hupp := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * (N : ℝ) by positivity)
    linarith
  have hnat : r k N ≤ ⌊ε * (N : ℝ) / log N⌋₊ := by
    apply csSup_le'
    rintro _ ⟨S, hS, hf, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ hpos).mpr (hcard S hS hf))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc]
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2
