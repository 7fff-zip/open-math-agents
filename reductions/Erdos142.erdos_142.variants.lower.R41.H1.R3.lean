import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41
import Mathlib.Combinatorics.Additive.Energy

/-! Relate interval density to the number of equal pair sums. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3

open Erdos142 Filter Real

/-- The second moment of the pair-sum counts on an interval. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    A.card ^ 4 ≤ 2 * N * Finset.addEnergy A A

/-- An intrinsic energy bound for sets avoiding ten terms, independent of diameter. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ A) →
    (Finset.addEnergy A A : ℝ) * log (A.card : ℝ) ^ 3 ≤ C * (A.card : ℝ) ^ 3

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41.H1 := by
  rintro hInterval ⟨C, hC, hEnergy⟩
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hk'
  have hLog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually (eventually_ge_atTop (16*C + 1)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1/2 : ℝ))).bound one_pos), eventually_gt_atTop (1 : ℕ)] with N hL hSlowN hN
  obtain ⟨A, hA, hFree, hr⟩ := exists_maximizer (by omega : 1 < k) N
  rw [hr]
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hn : 0 ≤ (N : ℝ) := by positivity
  norm_num only [one_add_one_eq_two, Real.rpow_two] at *
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).2
  have hs : log (N : ℝ) ^ 2 ≤ √(N : ℝ) := by
    simpa [Real.sqrt_eq_rpow, abs_of_nonneg (Real.rpow_nonneg hn _), Real.norm_of_nonneg, hn, sq_nonneg, Real.rpow_nonneg] using hSlowN
  by_cases h : (A.card : ℝ) ≤ √(N : ℝ)
  · exact (mul_le_mul h hs (sq_nonneg _) (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn)
  have ha : 0 < (A.card : ℝ) := (sqrt_nonneg _).trans_lt (lt_of_not_ge h)
  have hscale : log (N : ℝ) ≤ 2 * log (A.card : ℝ) := by
    have hx := (Real.sqrt_lt' ha).1 (lt_of_not_ge h)
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (N : ℝ)) hx.le
  have hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i*d ∈ A := by
    rintro ⟨a, d, hd, hall⟩
    exact (apFree_iff (by omega)).mp hFree ⟨a, d, hd, fun i hi => hall i (by omega)⟩
  have hi : (A.card : ℝ)^4 ≤ 2 * (N : ℝ) * (Finset.addEnergy A A : ℝ) := by
    exact_mod_cast hInterval N A hA
  have hp : log (N : ℝ)^3 ≤ (2*log (A.card : ℝ))^3 := by gcongr
  have hprod := mul_le_mul hi hp (by positivity) (by positivity)
  have hup := mul_le_mul_of_nonneg_left (hEnergy A hf) (show 0 ≤ 16 * (N : ℝ) by positivity)
  have hcancel : (A.card : ℝ)^3 * ((A.card : ℝ)*log (N : ℝ)^3) ≤
      (A.card : ℝ)^3 * (16*C*(N : ℝ)) := by nlinarith only [hprod, hup]
  have hb := le_of_mul_le_mul_left hcancel (pow_pos ha 3)
  apply le_of_mul_le_mul_right (a := log (N : ℝ))
  · have hc := mul_le_mul_of_nonneg_right (show 16*C ≤ log (N : ℝ) by change 16*C+1 ≤ log (N : ℝ) at hL; linarith) hn
    nlinarith only [hb, hc]
  · exact hlog

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3
