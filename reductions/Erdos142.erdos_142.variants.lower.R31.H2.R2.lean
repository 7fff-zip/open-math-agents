import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31

/-!
On each block [2^m, 2^(m+1)) give every point weight (m+1)/2^m.
The block has total weight m+1. Averaging translates of an extremizer
against the first j blocks yields a progression-free set with weight
at least its density times j(j+1)/4.

The uniform bound in H1 follows by the dyadic summation argument in
section 9 of Quasipolynomial Bounds for Arithmetic Progressions.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2

open Erdos142 Filter Finset
open scoped Topology

/-- Uniform logarithmically weighted harmonic bound for progression-free sets.
On the m-th dyadic block the weight is constant and comparable to log(2+n)/n.
The stretched exponential density bound makes the sum of the block bounds finite. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ B : Finset ℕ,
    (B : Set ℕ).IsAPOfLengthFree k →
    (∑ n ∈ B, ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n) ≤ C

/-- Weighted averaging of translates inside an interval. Summing the overlap over
all displacements counts each pair once, with fewer than 2N displacements. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ (B : Finset ℕ) (s t : ℕ), B ⊆ Ico 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      (A.card : ℝ) * (∑ n ∈ Ico 1 N, w n) ≤ 2 * (N : ℝ) * ∑ b ∈ B, w b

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

lemma translated_subset_free {A B : Finset ℕ} {s t k : ℕ} (hk : 1 < k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k)
    (hshift : ∀ b ∈ B, ∃ a ∈ A, b + s = a + t) :
    (B : Set ℕ).IsAPOfLengthFree k := by
  rw [apFree_iff hk] at hf ⊢
  rintro ⟨b, d, hd, hb⟩
  obtain ⟨a, _, ha⟩ := hshift b (by simpa using hb 0 (by omega))
  refine hf ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨a', ha', heq⟩ := hshift _ (hb i hi)
  exact (show a + i * d = a' by omega) ▸ ha'

lemma dyadic_weight_mass (j : ℕ) :
    (∑ n ∈ Ico 1 (2 ^ j), ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n) =
      (j : ℝ) * (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hblock : (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)),
        ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n) = (j : ℝ) + 1 := by
      calc
        _ = ∑ _n ∈ Ico (2 ^ j : ℕ) (2 ^ (j + 1)), ((j : ℝ) + 1) / 2 ^ j := by
          apply sum_congr rfl
          intro n hn
          rw [Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hn).1 (mem_Ico.mp hn).2]
        _ = _ := by
          have hcard : (Ico (2 ^ j : ℕ) (2 ^ (j + 1))).card = 2 ^ j := by
            rw [Nat.card_Ico, pow_succ]
            omega
          simp only [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
    rw [← sum_Ico_consecutive _ (Nat.one_le_pow j 2 (by decide))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)), ih, hblock]
    push_cast
    ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31.H2 := by
  intro hmass havg k hk hodd
  obtain ⟨C, hC⟩ := hmass k hk hodd
  let w := fun n : ℕ => ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n
  have bound (j : ℕ) :
      (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ≤ 4 * C / ((j : ℝ) + 1) := by
    obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by omega : 1 < k) (2 ^ j)
    obtain ⟨B, s, t, _, hshift, h⟩ := havg _ A hA w (fun n => by dsimp [w]; positivity)
    have hB := hC B (translated_subset_free (by omega) hfree hshift)
    change (∑ b ∈ B, w b) ≤ C at hB
    have hm : (∑ n ∈ Ico 1 (2 ^ j), w n) = (j : ℝ) * (j + 1) / 2 := dyadic_weight_mass j
    rw [hm, ← hcard, Nat.cast_pow, Nat.cast_ofNat] at h
    have hprod := h.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hprod]
  have hlim : Tendsto (fun j : ℕ => 4 * C / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun j => by positivity) bound hlim

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2
