import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R2
-- Credit: @Dolcruz

/-!
# Bertrand prime-modulus reduction with affine normalization for dyadic density bounds

`OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H2` asks, for every `k ≥ 3`, for
`ε > 0` such that eventually `(r k (2 ^ j) : ℝ) / 2 ^ j ≤ j ^ (-(1 + 2 * ε))`.

We reduce this dyadic interval bound to a cofinal prime-field bound on normalized subsets
`E : Finset (ZMod p)` (`0 ∈ E ∧ 1 ∈ E`):
1. `H1`: Given any `k`-AP-free `S ⊆ Icc 1 N` with `2 ≤ S.card`, Bertrand's postulate supplies a
   prime `p` with `2 * N < p ≤ 4 * N`, embedding `S` without wrap-around into `ZMod p`, and
   affine 2-transitivity moves two distinct elements of the image to `0` and `1`.
2. `H2`: Cofinal-length prime-field density bound
   `(E.card : ℝ) ≤ p / (log p) ^ (1 + 3 * ε)` for normalized `k`-AP-free `E : Finset (ZMod p)`
   with `0 ∈ E` and `1 ∈ E`.

In `main`, for large `j` we pick a maximizer `S ⊆ Icc 1 (2 ^ j)` of size `r k₀ (2 ^ j)`. If
`S.card ≤ 1`, then `1 / 2 ^ j ≤ j ^ (-(1 + 2 * ε))` eventually; otherwise `H1` and `H2` give
`r k₀ (2 ^ j) / 2 ^ j ≤ 4 * 2 ^ (1 + 3 * ε) / j ^ (1 + 3 * ε) ≤ j ^ (-(1 + 2 * ε))` eventually.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2

open Erdos142 Filter Real

private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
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

private lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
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

/-- Bertrand prime-modulus embedding with affine 2-transitivity normalization: every `k`-AP-free
`S ⊆ Icc 1 N` (`2 ≤ S.card`) embeds into `ZMod p` for a prime `p ∈ (2 * N, 4 * N]` as a
`k`-AP-free set containing `0` and `1`. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → 1 ≤ N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → 2 ≤ S.card →
    ∃ (p : ℕ) (E : Finset (ZMod p)), p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      E.card = S.card ∧ (0 : ZMod p) ∈ E ∧ (1 : ZMod p) ∈ E ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Cofinal-length prime-field saving beyond one logarithm restricted to normalized `k`-AP-free
subsets `E : Finset (ZMod p)` with `0 ∈ E` and `1 ∈ E`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E → (1 : ZMod p) ∈ E →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + 3 * ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H2 := by
  intro h1 h2 k₀ hk₀
  obtain ⟨k, hk₀k, ε, hε, hev⟩ := h2 k₀
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  refine ⟨ε, hε, ?_⟩
  let Kconst : ℝ := 4 * (2 : ℝ) ^ (1 + 3 * ε)
  have hK_ev : ∀ᶠ j : ℕ in atTop, Kconst ≤ (j : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Kconst
  have hlog_ev : ∀ᶠ j : ℕ in atTop, (1 + 2 * ε) * Real.log (j : ℝ) ≤ (j : ℝ) * Real.log 2 := by
    have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have hc : 0 < Real.log 2 / (1 + 2 * ε) := div_pos (Real.log_pos (by norm_num)) (by linarith)
    filter_upwards [ho.bound hc, eventually_ge_atTop 2] with j hj hj2
    have hlog_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h1j : Real.log (j : ℝ) ≤ (Real.log 2 / (1 + 2 * ε)) * (j : ℝ) := by
      simpa [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hj_nn, Real.rpow_one] using hj
    have hmul := mul_le_mul_of_nonneg_left h1j (show (0 : ℝ) ≤ 1 + 2 * ε by linarith)
    have hcancel : (1 + 2 * ε) * (Real.log 2 / (1 + 2 * ε) * (j : ℝ)) = (j : ℝ) * Real.log 2 := by
      field_simp [show (1 + 2 * ε : ℝ) ≠ 0 by linarith]
    linarith
  filter_upwards [eventually_ge_atTop (max P₀ 2), hK_ev, hlog_ev] with j hj hKj hlogj
  have hjP : P₀ ≤ j := le_trans (le_max_left _ _) hj
  have hj2 : 2 ≤ j := le_trans (le_max_right _ _) hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨S, hS, hfree_set, hcard⟩ := exists_maximizer (show 1 < k₀ by omega) (2 ^ j)
  rw [hcard]
  by_cases hS2 : 2 ≤ S.card
  · have hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k₀, a + i * d ∈ S := by
      have := (apFree_iff (show 1 < k₀ by omega)).mp hfree_set
      simpa using this
    have hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
      rintro ⟨a, d, hd, hAP⟩
      exact hfree₀ ⟨a, d, hd, fun i hi => hAP i (lt_of_lt_of_le hi hk₀k)⟩
    obtain ⟨p, E, hp, h2Np, hp4N, hEc, h0E, h1E, hEfree⟩ :=
      h1 k (2 ^ j) S (by omega) (Nat.one_le_two_pow) hS hfree hS2
    have hj_lt_pow : j < 2 ^ j := Nat.lt_two_pow_self
    have hpP₀ : P₀ ≤ p := by omega
    have hEbound := hP₀ p hpP₀ hp E h0E h1E hEfree
    have hP2 : (2 : ℝ) ^ j < (p : ℝ) := by
      have : 2 ^ j < p := by omega
      exact_mod_cast this
    have hP4 : (p : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
      have : p ≤ 4 * 2 ^ j := by omega
      exact_mod_cast this
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogP : (j : ℝ) / 2 ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ j) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hP2.le
      rw [Real.log_pow] at h1
      nlinarith
    have hpow : (j : ℝ) ^ (1 + 3 * ε) / (2 : ℝ) ^ (1 + 3 * ε) ≤
        Real.log (p : ℝ) ^ (1 + 3 * ε) := by
      rw [← Real.div_rpow hj0.le (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hlogP (by linarith)
    have hS_le : (S.card : ℝ) / (2 : ℝ) ^ j ≤ Kconst / (j : ℝ) ^ (1 + 3 * ε) := by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      rw [← hEc, div_le_iff₀ h2j_pos]
      calc (E.card : ℝ)
          ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + 3 * ε) := hEbound
        _ ≤ (4 * (2 : ℝ) ^ j) / ((j : ℝ) ^ (1 + 3 * ε) / (2 : ℝ) ^ (1 + 3 * ε)) :=
            div_le_div₀ (by positivity) hP4 (by positivity) hpow
        _ = Kconst / (j : ℝ) ^ (1 + 3 * ε) * (2 : ℝ) ^ j := by
            dsimp only [Kconst]
            field_simp
    have hsplit : (j : ℝ) ^ (1 + 3 * ε) = (j : ℝ) ^ ε * (j : ℝ) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_add hj0]
      congr 1
      ring
    have hK_div : Kconst / (j : ℝ) ^ (1 + 3 * ε) ≤ (j : ℝ) ^ (-(1 + 2 * ε)) := by
      rw [Real.rpow_neg hj0.le, ← one_div, hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow_nn : (0 : ℝ) ≤ (j : ℝ) ^ (1 + 2 * ε) := by positivity
      nlinarith
    exact hS_le.trans hK_div
  · have hS1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
    have hpow_le : (j : ℝ) ^ (1 + 2 * ε) ≤ (2 : ℝ) ^ j := by
      have h1 : (j : ℝ) ^ (1 + 2 * ε) = Real.exp ((1 + 2 * ε) * Real.log (j : ℝ)) := by
        rw [Real.rpow_def_of_pos hj0, mul_comm]
      have h2 : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [h1, h2]
      exact Real.exp_le_exp.mpr hlogj
    have h1_div : (1 : ℝ) / (2 : ℝ) ^ j ≤ (j : ℝ) ^ (-(1 + 2 * ε)) := by
      rw [Real.rpow_neg hj0.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow_le
    have hS_div : (S.card : ℝ) / (2 : ℝ) ^ j ≤ (1 : ℝ) / (2 : ℝ) ^ j :=
      div_le_div_of_nonneg_right hS1 (by positivity)
    exact hS_div.trans h1_div

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R2
