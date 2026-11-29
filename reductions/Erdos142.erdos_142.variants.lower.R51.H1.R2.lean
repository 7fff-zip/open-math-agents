import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! A multicolor progression bound and an interval translate covering give
a uniform inverse-square logarithmic density bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2

open Erdos142 Filter Real

/-- The multicolor van der Waerden bound at a polylogarithmic number of colors.
Equation (1.3) of Quasipolynomial Bounds for Arithmetic Progressions suffices. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ log (N : ℝ) ^ 4 →
      ∀ color : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

/-- Cover [1,N] by translates of a given nonempty set A. Encoding a signed
shift by its offset from N keeps the witnesses in the natural numbers.
For each x, exactly |A| of the 2N-1 possible offsets cover x. Independent
uniform choices thus give the bound by the first moment method. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) * A.card ≤ 4 * (N : ℝ) * log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q,
        ∃ b ∈ A, x + N = b + t j

/-- Extract a maximizing set and express freeness using positive differences.
The image argument follows no_step_of_free in lower.R1.H2.R1.H1.R1.H1.R4. -/
lemma extremizer (k N : ℕ) (hk : 1 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = r k N ∧
      ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ A := by
  classical
  let S := {Finset.card A | (A) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k)}
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hne : S.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro P hP hAP
    have he : P = ∅ := Set.subset_empty_iff.mp (by simpa using hP)
    exact (Set.not_isAPOfLength_empty (zero_lt_one.trans hk') (he ▸ hAP)).elim
  have hb : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hf, hcard⟩ := Nat.sSup_mem hne hb
  refine ⟨A, hA, hcard, ?_⟩
  rintro ⟨b, d, hd, hterms⟩
  let f (i : ℕ) := b + i * d
  let P := (Finset.range k).image f
  have hinj : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hsize : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hsub : (P : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  apply hk'.not_ge (hf _ hsub ⟨b, d, by simp [hsize], ?_⟩)
  ext x
  simp [P, f]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H1 := by
  classical
  intro hmono hcover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmono k hk hres, hlog.eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_ge_atTop (3 : ℕ)] with N hRam hL hN
  change 4 ≤ log (N : ℝ) at hL
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, rpow_natCast]
  obtain ⟨A, hA, hsize, hfree⟩ := extremizer k N (by omega)
  rw [← hsize]
  by_contra! hlarge
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hdense := (div_lt_iff₀ (sq_pos_of_pos hLpos)).mp hlarge
  have hpos : 0 < A.card := by
    by_contra! hz
    have hz' : A.card = 0 := by omega
    simp [hz'] at hdense
    exact (Nat.cast_nonneg N).not_gt hdense
  obtain ⟨q, hq, hcost, t, hcov⟩ := hcover N hN A hA (Finset.card_pos.mp hpos)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbudget : (q : ℝ) ≤ log (N : ℝ) ^ 4 := by
    apply le_of_mul_le_mul_right _ hNpos
    calc
      (q : ℝ) * N ≤ q * ((A.card : ℝ) * log (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdense.le (by positivity)
      _ = (q * (A.card : ℝ)) * log (N : ℝ) ^ 2 := by ring
      _ ≤ (4 * (N : ℝ) * log (N : ℝ)) * log (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcost (sq_nonneg _)
      _ = 4 * ((N : ℝ) * log (N : ℝ) ^ 3) := by ring
      _ ≤ log (N : ℝ) * ((N : ℝ) * log (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = log (N : ℝ) ^ 4 * N := by ring
  let color (x : ℕ) : Fin q :=
    if hx : x ∈ Finset.Icc 1 N then (hcov x hx).choose else ⟨0, hq⟩
  have hpoint (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      ∃ b ∈ A, x + N = b + t (color x) := by
    simpa only [color, dif_pos hx] using (hcov x hx).choose_spec
  obtain ⟨a, d, hd, hm⟩ := hRam q hq hbudget color
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hm 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := hpoint a ha
  apply hfree
  refine ⟨b, d, hd, ?_⟩
  intro i hi
  obtain ⟨hiN, hcolor⟩ := hm i hi
  obtain ⟨v, hv, he⟩ := hpoint _ hiN
  rw [hcolor] at he
  have : b + i * d = v := by omega
  rwa [this]

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2
