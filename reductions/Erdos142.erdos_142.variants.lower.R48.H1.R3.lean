import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48

/-!
We test a progression-free set against the weights given by a logarithmic power
divided by the index. Translating the set through an interval of length twice its
ambient length counts each weight once per element of the set. A uniform bound on
weighted mass therefore converts growth of the full weight sum into density decay.

The choice of weights allows a small loss in the exponent. A density bound with
exponent `1 + ε` would bound the mass in dyadic block `j` by a constant times
`j ^ (s - 1 - ε)`, which is summable for `0 < s < ε`.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3

open Asymptotics Erdos142 Filter

/-- A weighted finite form of the Erdős reciprocal-sum conjecture.
The constant is uniform over all finite sets avoiding the given progression length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ s C : ℝ, 0 < s ∧
    ∀ A : Finset ℕ,
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      ∑ n ∈ A, (Real.log (n : ℝ)) ^ s / n ≤ C

/-- The total logarithmically weighted harmonic mass on an initial interval.
This lower estimate follows by integrating on the interval from √N to N. -/
def H2 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * (Real.log (N : ℝ)) ^ (1 + s) ≤
      ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ s / n

lemma no_pos_ap_of_free {S : Finset ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hmem⟩
  let f : ℕ → ℕ := fun i => a + i * d
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range k).image f
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hf]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hkle : (k : ℕ∞) ≤ 1 := hfree _ hsub hap
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  omega

lemma exists_extremizer (k N : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = r k N ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hbound : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (hEmpty ▸ hAP)).elim
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnonempty hbound
  exact ⟨S, hS, hcard, no_pos_ap_of_free hk hfree⟩

/-- Every column of the translation incidence matrix contains exactly one shift per
element of the extremal set. Each row is itself progression-free. -/
lemma translate_average {k N : ℕ} (hk : 3 ≤ k) (w : ℕ → ℝ) (C : ℝ)
    (hC : ∀ B : Finset ℕ,
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B) → ∑ x ∈ B, w x ≤ C) :
    (r k N : ℝ) * (∑ x ∈ Finset.Icc 1 N, w x) ≤ (2 * (N : ℝ)) * C := by
  classical
  obtain ⟨A, hA, hcard, hfree⟩ := exists_extremizer k N hk
  let I := Finset.Icc 1 N
  let T := Finset.range (2 * N)
  let B (t : ℕ) := I.filter (fun x => t + x ∈ A.image (N + ·))
  have hrow (t : ℕ) : ∑ x ∈ B t, w x ≤ C := by
    apply hC
    rintro ⟨a, d, hd, hall⟩
    have hm (i : ℕ) (hi : i < k) :
        ∃ b ∈ A, N + b = t + (a + i * d) :=
      Finset.mem_image.mp (Finset.mem_filter.mp (hall i hi)).2
    obtain ⟨b, _, hb⟩ := hm 0 (by omega)
    simp only [zero_mul, add_zero] at hb
    apply hfree
    refine ⟨b, d, hd, fun i hi => ?_⟩
    obtain ⟨v, hv, he⟩ := hm i hi
    rwa [show b + i * d = v by omega]
  have hcol (x : ℕ) (hx : x ∈ I) :
      T.filter (fun t => t + x ∈ A.image (N + ·)) = A.image (fun a => N + a - x) := by
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hx
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).2
      exact Finset.mem_image.mpr ⟨a, ha, by omega⟩
    · intro ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      have haN := (Finset.mem_Icc.mp (hA ha)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨a, ha, by omega⟩⟩
  have hcolumn_sum (x : ℕ) (hx : x ∈ I) :
      (∑ t ∈ T, if t + x ∈ A.image (N + ·) then w x else 0) = A.card * w x := by
    have hxN := (Finset.mem_Icc.mp hx).2
    rw [← Finset.sum_filter, hcol x hx, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_image_of_injective]
    intro a b hab
    dsimp at hab
    omega
  calc
    _ = ∑ x ∈ I, (A.card : ℝ) * w x := by rw [← Finset.mul_sum, hcard]
    _ = ∑ t ∈ T, ∑ x ∈ B t, w x := by
      simp_rw [B, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x hx => (hcolumn_sum x hx).symm
    _ ≤ ∑ _t ∈ T, C := Finset.sum_le_sum fun t _ => hrow t
    _ = _ := by simp [T]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48.H1 := by
  intro hmass hweight k hk
  obtain ⟨s, C, hs, hC⟩ := hmass k hk
  obtain ⟨c, hc, hsum⟩ := hweight s hs
  refine ⟨s, hs, IsBigO.of_bound (2 * C / c) ?_⟩
  filter_upwards [hsum, eventually_gt_atTop (1 : ℕ)] with N hN hlarge
  have hp : 0 < (Real.log (N : ℝ)) ^ (1 + s) :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hlarge)) _
  have havg := translate_average (N := N) hk (fun n => (Real.log (n : ℝ)) ^ s / n) C hC
  have h := (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (r k N) : (0 : ℝ) ≤ _)).trans havg
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hp.le)]
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos hc hp)]
  linarith only [h]

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3
