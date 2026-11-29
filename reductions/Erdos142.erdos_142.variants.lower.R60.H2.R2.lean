import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-! A translate covering transfers a multicolor progression bound to extremal density. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2

open Erdos142 Filter Real

/-- Cover an interval by translates of an arbitrary set A. The shift is encoded
by adding N to both sides so that all indices are natural. For a fixed point,
exactly A.card of the 2*N possible shifts cover it. Independent shifts and
the union bound give a cover at the indicated threshold. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * log N < (q : ℝ) * A.card →
    ∃ (shift : Fin q → ℕ) (color : ℕ → Fin q),
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, y + N = x + shift (color x)

/-- A multicolor van der Waerden estimate for the specified lengths.
The quasipolynomial coloring threshold in section 1 of Quasipolynomial
Bounds for Arithmetic Progressions (2026) suffices for this range of q. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ log (N : ℝ) ^ 4 →
      ∀ color : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
        ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

-- The following two helpers are from the repository's Erdos142 lower R2.
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H2 := by
  intro cover ramsey k hk hmod
  refine ⟨1, zero_lt_one, ?_⟩
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ramsey k hk hmod, hLog.eventually_ge_atTop 4,
    eventually_ge_atTop (2 : ℕ)] with N force hlarge hN
  let L := log (N : ℝ)
  change 4 ≤ L at hlarge
  have hL : 0 < L := by linarith
  have hk' : 1 < k := by omega
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer hk' N
  rw [← hcard]
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  change (A.card : ℝ) ≤ (N : ℝ) / L ^ 2
  by_contra! hbig
  have hbig' := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hbig
  let q := ⌈2 * L ^ 3⌉₊
  have hlow : 2 * L ^ 3 ≤ (q : ℝ) := Nat.le_ceil _
  have hhigh : (q : ℝ) ≤ L ^ 4 := by
    have hc : (q : ℝ) < 2 * L ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcube : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (pow_nonneg hL.le 3)]
  have hbudget : 2 * (N : ℝ) * L < (q : ℝ) * A.card := by
    calc
      2 * (N : ℝ) * L < 2 * L * ((A.card : ℝ) * L ^ 2) := by
        linarith only [mul_lt_mul_of_pos_right hbig' (show 0 < 2 * L by positivity)]
      _ = (2 * L ^ 3) * A.card := by ring
      _ ≤ (q : ℝ) * A.card := mul_le_mul_of_nonneg_right hlow (by positivity)
  obtain ⟨shift, color, covers⟩ := cover N q A hN hA hbudget
  obtain ⟨a, d, hd, hmono⟩ := force q hhigh color
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := covers a ha
  apply no_positive_step hk' hfree
  refine ⟨b, d, hd, ?_⟩
  intro i hi
  obtain ⟨hin, hcolor⟩ := hmono i hi
  obtain ⟨y, hy, hey⟩ := covers _ hin
  rw [hcolor] at hey
  have heq : b + i * d = y := by omega
  change b + i * d ∈ A
  rw [heq]
  exact hy

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2
