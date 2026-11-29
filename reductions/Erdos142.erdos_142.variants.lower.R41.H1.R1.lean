import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41

/-! A weighted reciprocal-sum criterion for a uniform logarithmic saving. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1

open Erdos142 Filter Real

/-- A uniform logarithmically weighted reciprocal-sum bound for sets avoiding
ten-term progressions. The quasipolynomial estimate for length ten suffices:
on the dyadic block starting at 2^j the weight is at most O(j^2 / 2^j). -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ T : Finset ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ T) →
    ∑ x ∈ T, (log (x : ℝ)) ^ 2 / x ≤ C

/-- Some translate of a subset of S captures a share of the logarithmic weight
on [1,N]. Averaging over the 2N-1 shifts counts each pair (s,x) once, and
the total weight on [1,N] is asymptotic to (log N)^3 / 3. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    ∃ (T : Finset ℕ) (u v : ℕ), T ⊆ Finset.Icc 1 N ∧
      (∀ x ∈ T, ∃ s ∈ S, x + u = s + v) ∧
      (S.card : ℝ) * (log (N : ℝ)) ^ 3 ≤
        10 * (N : ℝ) * ∑ x ∈ T, (log (x : ℝ)) ^ 2 / x

/-- Translating the first k points of a ten-term progression preserves its step. -/
lemma no_ten_of_translate {S T : Finset ℕ} {u v k : ℕ}
    (hk : 1 < k) (hk' : k ≤ 10) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hshift : ∀ x ∈ T, ∃ s ∈ S, x + u = s + v) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ T := by
  rintro ⟨a, d, hd, hT⟩
  obtain ⟨b, _, hb⟩ := hshift a (by simpa using hT 0 (by decide))
  let P := (Finset.range k).image fun i => b + i * d
  have hinj : Function.Injective (fun i : ℕ => b + i * d) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hsub : (P : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    obtain ⟨s, hs, he⟩ := hshift _ (hT i (by omega))
    exact (show b + i * d = s by omega) ▸ hs
  have hAP : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, by simp [hcard], ?_⟩
    ext x
    simp [P]
  exact (not_le_of_gt hk) (by exact_mod_cast hfree _ hsub hAP)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41.H1 := by
  rintro ⟨C, hC⟩ havg
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hk'
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [havg, hlog.eventually (eventually_gt_atTop (max 0 (10 * C)))]
    with N hN hlarge
  have hpos : 0 < log (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hscale : 10 * C ≤ log (N : ℝ) := (le_max_right _ _).trans hlarge.le
  let E : Set ℕ := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have he : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega))
      (he ▸ hAP)).elim
  have hbd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hs, hfree, hcard⟩ := Nat.sSup_mem hne hbd
  change S.card = r k N at hcard
  obtain ⟨T, u, v, _, hshift, hmass⟩ := hN S hs
  have hweight := hC T (no_ten_of_translate (by omega) hk' hfree hshift)
  have hprod : (S.card : ℝ) * (log (N : ℝ)) ^ 3 ≤ (N : ℝ) * log (N : ℝ) := calc
    _ ≤ 10 * (N : ℝ) * C := hmass.trans (mul_le_mul_of_nonneg_left hweight (by positivity))
    _ = (N : ℝ) * (10 * C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  rw [← hcard]
  norm_num
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  apply le_of_mul_le_mul_right _ hpos
  simpa only [pow_succ, mul_assoc] using hprod

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1
