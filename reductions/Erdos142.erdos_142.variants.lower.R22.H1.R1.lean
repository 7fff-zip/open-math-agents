import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22

/-! Apply the finite density bound to an extremizing set, then substitute
`t = log (log N)` in the exponential comparison. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1

open Asymptotics Erdos142 Filter Real

/-- The finite-set form of the quantitative density bound in OpenAI's
Quasipolynomial Bounds for Arithmetic Progressions, Lean model. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * N * exp (-c * (log (log N)) ^ (1 + η))

/-- A positive superlinear power in the exponent beats exponential decay
with unit rate. -/
def H2 : Prop :=
  ∀ c η : ℝ, 0 < c → 0 < η →
    (fun t : ℝ => exp (-c * t ^ (1 + η))) =o[atTop] (fun t => exp (-t))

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22.H1 := by
  intro hdensity hdecay k hk
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := hdensity k hk
  have hscale : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [isLittleO_iff]
  intro ε hε
  have hsmall := (hdecay c η hc hη).bound (div_pos hε hC)
  filter_upwards [hscale.eventually hsmall, eventually_ge_atTop (3 : ℕ)] with N hs hN
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (k := k) (by omega) N
  have hsize := hbound N hN S hS (no_positive_step (by omega) hfree)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  change ‖exp (-c * (log (log N)) ^ (1 + η))‖ ≤ ε / C * ‖exp (-log (log N))‖ at hs
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (exp_pos _).le,
    exp_neg, exp_log hlog] at hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← hcard]
  calc
    (S.card : ℝ) ≤ C * N * exp (-c * (log (log N)) ^ (1 + η)) := hsize
    _ ≤ C * N * (ε / C * (log N)⁻¹) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ε * (N / log (N : ℝ)) := by field_simp

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1
