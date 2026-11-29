import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32

/-! Reduce the extremal bound to progression existence for sets with controlled
density on long subprogressions. An affine restriction preserves progression
freeness, and the weighted density pays for the loss in interval length. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R2

open Erdos142 Filter Real

/-- Extract an affine copy of a set whose density on every subprogression of length
at least the square root of the ambient length is at most four times its density.
To see the choice of weight, restrict to a subprogression violating the bound.
The density increases by a factor greater than four and the logarithm of the
length decreases by at most a factor of two. The weighted density thus increases
for every exponent in the indicated range. The length strictly decreases. -/
def H1 : Prop :=
  ∀ (p : ℝ), 1 ≤ p → p ≤ 2 → ∀ (N : ℕ), 2 ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N →
    ∃ (M a q : ℕ) (B : Finset ℕ), 2 ≤ M ∧ M ≤ N ∧ 0 < q ∧
      B ⊆ Finset.range M ∧ (∀ b ∈ B, a + b * q ∈ A) ∧
      (A.card : ℝ) * log (N : ℝ) ^ p / N ≤ (B.card : ℝ) * log (M : ℝ) ^ p / M ∧
      ∀ u d L : ℕ, 0 < d → M ≤ L ^ 2 → u + (L - 1) * d < M →
        M * ((Finset.range L).filter (fun i ↦ u + i * d ∈ B)).card ≤ 4 * L * B.card

/-- Progression existence for sets with bounded density on long subprogressions.
The exponent is shared across lengths, while the threshold constant may depend on k. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∃ C : ℝ,
    ∀ (M : ℕ), 2 ≤ M → ∀ B : Finset ℕ, B ⊆ Finset.range M →
      (∀ u d L : ℕ, 0 < d → M ≤ L ^ 2 → u + (L - 1) * d < M →
        M * ((Finset.range L).filter (fun i ↦ u + i * d ∈ B)).card ≤ 4 * L * B.card) →
      C < (B.card : ℝ) * log (M : ℝ) ^ (1 + δ) / M →
      ∃ x t : ℕ, 0 < t ∧ ∀ i < k, x + i * t ∈ B

-- The next two finite-set lemmas are from the parent problem’s reduction R3.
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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32.H2 := by
  intro extract countAP
  obtain ⟨δ, hδ, hδ1, countAP⟩ := countAP
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro k hk hk5
  obtain ⟨C, hC⟩ := countAP k hk hk5
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrow : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp hlog
  filter_upwards [eventually_ge_atTop (2 : ℕ), hgrow.eventually_ge_atTop C] with N hN hlarge
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) N
  obtain ⟨M, a, q, B, hM, -, hq, hB, hmap, hweight, hspread⟩ :=
    extract (1 + δ) (by linarith) (by linarith) N hN A hA
  have hbound : (B.card : ℝ) * log (M : ℝ) ^ (1 + δ) / M ≤ C := by
    by_contra! h
    obtain ⟨x, t, ht, hterms⟩ := hC M hM B hB hspread h
    apply (apFree_iff (by omega : 1 < k)).mp hfree
    refine ⟨a + x * q, t * q, Nat.mul_pos ht hq, ?_⟩
    intro i hi
    have hmem := hmap _ (hterms i hi)
    simpa only [Finset.mem_coe, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using hmem
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogpos := log_pos hNreal
  have hsmall : 0 < log (N : ℝ) ^ (δ / 2) := rpow_pos_of_pos hlogpos _
  have h := (div_le_iff₀ (zero_lt_one.trans hNreal)).mp ((hweight.trans hbound).trans hlarge)
  have hsplit : log (N : ℝ) ^ (1 + δ) =
      log (N : ℝ) ^ (1 + δ / 2) * log (N : ℝ) ^ (δ / 2) := by
    rw [← rpow_add hlogpos]
    congr 1
    ring
  rw [hsplit, ← mul_assoc, mul_comm (log (N : ℝ) ^ (δ / 2))] at h
  rw [hcard, le_div_iff₀ (rpow_pos_of_pos hlogpos _)]
  exact le_of_mul_le_mul_right h hsmall

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R2
