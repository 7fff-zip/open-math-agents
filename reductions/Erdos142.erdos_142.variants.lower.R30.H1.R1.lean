import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30

/-!
If a progression-free set has density greater than the inverse square of the
logarithm, its translates cover the interval using at most four times the
cube of the logarithm many shifts. Color each point by one covering shift.
A monochromatic progression then translates back into the original set.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1

open Erdos142 Filter Real

/-- A quantitative van der Waerden bound for a growing palette. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (T : Finset ℕ) (f : ℕ → ℕ), (T.card : ℝ) ≤ 4 * (log N) ^ 3 →
      (∀ x ∈ Finset.Icc 1 N, f x ∈ T) →
      ∃ a d c : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ Finset.Icc 1 N ∧ f (a + j * d) = c

/-- Cover a shifted interval by translates of an arbitrary nonempty subset.
Sampling shifts uniformly from zero through twice N gives each point
a covering probability of at least card A divided by (2N + 1). -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ T : Finset ℕ, (T.card : ℝ) * A.card ≤ 4 * N * log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, x + N = t + y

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30.H1 := by
  classical
  intro hmono hcover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hmod
  filter_upwards [hmono k hk hmod, hcover, eventually_gt_atTop (1 : ℕ)] with N hRam hCov hN
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard]
  by_contra! hlarge
  have hpos : (0 : ℝ) < A.card := lt_trans (by positivity) hlarge
  have hdense := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hlarge
  obtain ⟨T, hcost, hcov⟩ := hCov A hA (Finset.card_pos.mp (by exact_mod_cast hpos))
  have hpalette : (T.card : ℝ) ≤ 4 * (log N) ^ 3 := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hcost, mul_lt_mul_of_pos_left hdense (show 0 < 4 * log N by positivity)]
  let f (x : ℕ) := if hx : x ∈ Finset.Icc 1 N then (hcov x hx).choose else 0
  have hf (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      f x ∈ T ∧ ∃ y ∈ A, x + N = f x + y := by
    simpa only [f, dif_pos hx] using (hcov x hx).choose_spec
  obtain ⟨a, d, c, hd, hprog⟩ := hRam T f hpalette (fun x hx ↦ (hf x hx).1)
  have hpre (j : ℕ) (hj : j < k) : ∃ y ∈ A, a + j * d + N = c + y := by
    obtain ⟨hx, hc⟩ := hprog j hj
    simpa only [hc] using (hf _ hx).2
  obtain ⟨b, _, hb⟩ := hpre 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hb
  apply no_positive_step (by omega : 1 < k) hfree
  refine ⟨b, d, hd, ?_⟩
  intro j hj
  obtain ⟨y, hy, heq⟩ := hpre j hj
  have : b + j * d = y := by omega
  change b + j * d ∈ A
  rwa [this]

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1
