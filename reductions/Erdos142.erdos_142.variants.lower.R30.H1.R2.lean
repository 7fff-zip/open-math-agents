import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30

/-!
A translate cover colors every point by a shift taking it into an extremal
set. A monochromatic progression then translates to a progression in that set.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2

open Erdos142 Filter Real

/-- Cover an interval by translates of any nonempty subset. Averaging over
the differences of two interval points covers at least a fraction
|A| / (2N) of the uncovered points at each round. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ T : Finset ℤ, (T.card : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, (x : ℤ) + t = y

/-- A multicolor van der Waerden bound at a cubic logarithmic color budget.
The interval threshold may depend on the progression length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → ℤ, (((Finset.Icc 1 N).image c).card : ℝ) ≤ 4 * log (N : ℝ) ^ 3 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

lemma extremizer {k N : ℕ} (hk : 3 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let E : Set ℕ := {m | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = m}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro S hS hAP
    have he : S = ∅ := Set.subset_empty_iff.mp (by simpa using hS)
    have hkpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hkpos (he ▸ hAP)).elim
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    simpa using Finset.card_mono hA
  obtain ⟨A, hA, hf, he⟩ := Nat.sSup_mem hne hbdd
  exact ⟨A, hA, hf, he⟩

lemma excludes_progression {k b d : ℕ} {A : Finset ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (h : ∀ i < k, b + i * d ∈ A) : False := by
  let f (i : ℕ) := b + i * d
  let P := (Finset.range k).image f
  have hinj : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hsub : (P : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h i (Finset.mem_range.mp hi)
  have hshort := hfree _ hsub ⟨b, d, by simp [hcard], by ext x; simp [P, f]⟩
  have : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k by omega)
  exact this.not_ge hshort

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30.H1 := by
  classical
  intro hcover hramsey
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hmod
  filter_upwards [hcover, hramsey k hk hmod, eventually_gt_atTop (1 : ℕ)]
    with N cover ramsey hN
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer (N := N) hk
  rw [← hcard, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  by_contra! hlarge
  have hsize := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hlarge
  have hpos : 0 < (A.card : ℝ) :=
    lt_of_le_of_lt (by positivity) hlarge
  obtain ⟨T, hcost, hshift⟩ := cover A hA (Finset.card_pos.mp (by exact_mod_cast hpos))
  let c (x : ℕ) : ℤ := if hx : x ∈ Finset.Icc 1 N then (hshift x hx).choose else 0
  have hc (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      c x ∈ T ∧ ∃ y ∈ A, (x : ℤ) + c x = y := by
    simpa only [c, dif_pos hx] using (hshift x hx).choose_spec
  have himage : (Finset.Icc 1 N).image c ⊆ T := by
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (hc x hx).1
  have hbudget : (T.card : ℝ) ≤ 4 * log (N : ℝ) ^ 3 := by
    apply le_of_lt
    apply (mul_lt_mul_iff_left₀ hpos).mp
    calc
      (T.card : ℝ) * A.card ≤ 4 * N * log (N : ℝ) := hcost
      _ < (A.card * log (N : ℝ) ^ 2) * (4 * log (N : ℝ)) := by
        linarith only [mul_lt_mul_of_pos_right hsize (show 0 < 4 * log (N : ℝ) by positivity)]
      _ = _ := by ring
  obtain ⟨a, d, hd, hmono⟩ := ramsey c
    ((show (((Finset.Icc 1 N).image c).card : ℝ) ≤ T.card by
      exact_mod_cast Finset.card_mono himage).trans hbudget)
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := (hc a ha).2
  apply excludes_progression hk hd hfree (b := b)
  intro i hi
  obtain ⟨hx, heq⟩ := hmono i hi
  obtain ⟨y, hy, hyEq⟩ := (hc _ hx).2
  rw [heq, Nat.cast_add] at hyEq
  have : b + i * d = y := by omega
  exact this ▸ hy

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2
