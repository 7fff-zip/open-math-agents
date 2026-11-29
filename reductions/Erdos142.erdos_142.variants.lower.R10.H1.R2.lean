import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10

/-! A weighted bound on progression-free sets controls their cardinalities
after averaging over translates of an interval. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2

open Erdos142 Finset Filter Real

/-- Uniform weighted mass of a finite progression-free set. The weight is the
forward difference of the cube of the logarithm. On the m-th dyadic interval
it is bounded by a constant times (1 + m)^2 / 2^m, so the dyadic weighted
summation proposition in OpenAI, Quasipolynomial Bounds for Arithmetic
Progressions, Proposition 11.1 and estimate (11.1), gives this statement. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ C : ℝ, ∀ T : Finset ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) →
    ∑ x ∈ T, (log ((x + 1 : ℕ) : ℝ) ^ 3 - log (x : ℝ) ^ 3) ≤ C

/-- Finite translate averaging for an arbitrary real weight. Sum over the
2N shifts t in [0,2N). For each x in [0,N) and s in S, the pair contributes
w(x) at the unique shift t = x + N - s. One shift attains the average. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ), 0 < N → S ⊆ Icc 1 N →
    ∃ t : ℕ, (S.card : ℝ) * (∑ x ∈ range N, w x) ≤
      (2 * (N : ℝ)) * ∑ x ∈ (range N).filter (fun x => x + N ∈ S.image (t + ·)), w x

/-- A progression in the translated window pulls back with the same difference.
The construction of the progression as an image of a range follows the
contains_progression lemma of reduction lower.R1.H2.R2. -/
lemma window_free {k N t : ℕ} {S : Finset ℕ} (hk : 4 ≤ k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ (range N).filter (fun x => x + N ∈ S.image (t + ·)) := by
  rintro ⟨a, d, hd, h⟩
  obtain ⟨b, _, hb⟩ := mem_image.mp (mem_filter.mp (h 0 (by omega))).2
  simp only [zero_mul, add_zero] at hb
  let f (i : ℕ) := b + i * d
  have hinj : Function.Injective f := fun _ _ hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (range k).image f
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    rintro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨s, hs, heq⟩ := mem_image.mp (mem_filter.mp (h i (mem_range.mp hi))).2
    have : f i = s := by dsimp [f]; omega
    change f i ∈ S
    exact this.symm ▸ hs
  have hcard : P.card = k := by simp [P, card_image_of_injective _ hinj]
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, ?_, ?_⟩
    · simpa using congrArg (fun m : ℕ => (m : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hsmall : k ≤ 1 := by exact_mod_cast hfree _ hsub hap
  omega

lemma weighted_card_bound {k N : ℕ} {C : ℝ} (hk : 4 ≤ k) (hN : 0 < N)
    (hmass : ∀ T : Finset ℕ, (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) →
      ∑ x ∈ T, (log ((x + 1 : ℕ) : ℝ) ^ 3 - log (x : ℝ) ^ 3) ≤ C)
    (havg : H2) : (r k N : ℝ) * log (N : ℝ) ^ 3 ≤ 2 * (N : ℝ) * C := by
  let sizes : Set ℕ := {card S | (S) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hbounded : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (card_le_card hS).trans_eq (Nat.card_Icc 1 N)
  have hne : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hempty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (hempty ▸ hAP)).elim
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbounded
  change S.card = r k N at hcard
  let F (x : ℕ) := log (x : ℝ) ^ 3
  obtain ⟨t, ht⟩ := havg N S (fun x => F (x+1) - F x) hN hS
  rw [sum_range_sub F, hcard] at ht
  simpa [F] using ht.trans
    (mul_le_mul_of_nonneg_left (hmass _ (window_free (t := t) hk hfree)) (by positivity))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10.H1 := by
  intro hmass havg
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk heven
  obtain ⟨C, hC⟩ := hmass k hk heven
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 * C), hlog.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with N hlarge hpos hN
  have h := weighted_card_bound hk hN hC havg
  change 0 < log (N : ℝ) at hpos
  change 2 * C ≤ log (N : ℝ) at hlarge
  rw [show (1 : ℝ) + 1 = 2 by norm_num, rpow_two, le_div_iff₀ (sq_pos_of_pos hpos)]
  apply (le_of_mul_le_mul_right _ hpos)
  calc
    (r k N : ℝ) * log (N : ℝ) ^ 2 * log (N : ℝ) = (r k N : ℝ) * log (N : ℝ) ^ 3 := by ring
    _ ≤ 2 * N * C := h
    _ ≤ (N : ℝ) * log (N : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg N)]

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2
