import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1
import Mathlib

/-!
# Trimming a `k`-AP-free set to its span (step `H1`)

For a nonempty `k`-AP-free `S ⊆ [1, N]` with minimum `a` and maximum `b`, the shift `s = a - 1` and
`N' = b - a + 1` give `S' = {j ∈ [1, N'] : s + j ∈ S}` with `|S'| = |S|`, `1, N' ∈ S'`, `S'` `k`-AP-free and
`k |S'| ≤ (k - 1) (N' + k - 1)`.

Proof. `j ↦ s + j` is a bijection from `S'` onto `S`, and it maps progressions to progressions. For the last
bound, `j ↦ (j - 1) / k` maps `S'` into `range ((N' + k - 1) / k)` and every fibre lies in a block of `k`
consecutive integers; a fibre with `k` elements would be a whole block, a progression of difference one.

The lemma `apFree_iff` is taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142Trim

open Erdos142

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
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem h1_main : ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
    ∃ s N' : ℕ, 1 ≤ N' ∧ N' ≤ N ∧
      (∀ j ∈ Finset.Icc 1 N', s + j ∈ Finset.Icc 1 N) ∧
      let S' := (Finset.Icc 1 N').filter (fun j => s + j ∈ S)
      S'.card = S.card ∧ 1 ∈ S' ∧ N' ∈ S' ∧ (S' : Set ℕ).IsAPOfLengthFree k ∧
      k * S'.card ≤ (k - 1) * (N' + k - 1) := by
  intro k N S hk hN hS hfree hpos
  have hne : S.Nonempty := Finset.card_pos.mp hpos
  obtain ⟨a, ha⟩ : ∃ a, a = S.min' hne := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S.max' hne := ⟨_, rfl⟩
  have haS : a ∈ S := by rw [ha]; exact S.min'_mem hne
  have hbS : b ∈ S := by rw [hb]; exact S.max'_mem hne
  have hale : ∀ x ∈ S, a ≤ x := fun x hx => by rw [ha]; exact S.min'_le x hx
  have hble : ∀ x ∈ S, x ≤ b := fun x hx => by rw [hb]; exact S.le_max' x hx
  have ha1 := Finset.mem_Icc.mp (hS haS)
  have hb1 := Finset.mem_Icc.mp (hS hbS)
  have hab : a ≤ b := hale b hbS
  have hS0 := (apFree_iff (by omega)).mp hfree
  refine ⟨a - 1, b - a + 1, by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [Finset.mem_Icc]
    omega
  intro S'
  have hmem : ∀ j, j ∈ S' ↔ (1 ≤ j ∧ j ≤ b - a + 1) ∧ a - 1 + j ∈ S := by
    intro j
    show j ∈ (Finset.Icc 1 (b - a + 1)).filter (fun j => a - 1 + j ∈ S) ↔ _
    rw [Finset.mem_filter, Finset.mem_Icc]
  have himg : S'.image (fun j => a - 1 + j) = S := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ((hmem j).mp hj).2
    · intro hx
      have h1 := hale x hx
      have h2 := hble x hx
      have e : a - 1 + (x - a + 1) = x := by omega
      refine ⟨x - a + 1, (hmem _).mpr ⟨by omega, ?_⟩, e⟩
      rw [e]
      exact hx
  have hcard : S'.card = S.card := by
    have h := Finset.card_image_of_injective S' (f := fun j => a - 1 + j)
      (fun x y h => Nat.add_left_cancel h)
    rw [himg] at h
    exact h.symm
  have h1mem : 1 ∈ S' := by
    have e : a - 1 + 1 = a := by omega
    exact (hmem 1).mpr ⟨⟨le_rfl, by omega⟩, by rw [e]; exact haS⟩
  have hNmem : b - a + 1 ∈ S' := by
    have e : a - 1 + (b - a + 1) = b := by omega
    exact (hmem _).mpr ⟨⟨by omega, le_rfl⟩, by rw [e]; exact hbS⟩
  have hS'0 : ¬ ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i * d ∈ (S' : Set ℕ) := by
    rintro ⟨x, d, hd, hx⟩
    apply hS0
    refine ⟨a - 1 + x, d, hd, fun i hi => ?_⟩
    have h2 := ((hmem _).mp (Finset.mem_coe.mp (hx i hi))).2
    have e : a - 1 + x + i * d = a - 1 + (x + i * d) := by ring
    rw [e]
    exact Finset.mem_coe.mpr h2
  have hfiber : ∀ t ∈ S'.image (fun j => (j - 1) / k),
      (S'.filter (fun j => (j - 1) / k = t)).card ≤ k - 1 := by
    intro t _
    by_contra hcon
    have hge : k ≤ (S'.filter (fun j => (j - 1) / k = t)).card := by omega
    have hsub : S'.filter (fun j => (j - 1) / k = t) ⊆ Finset.Icc (t * k + 1) (t * k + k) := by
      intro j hj
      obtain ⟨hjS, hjt⟩ := Finset.mem_filter.mp hj
      have hj1 := ((hmem j).mp hjS).1.1
      have h1 : (j - 1) / k * k ≤ j - 1 := Nat.div_mul_le_self _ _
      have h2 : j - 1 < (j - 1) / k * k + k := Nat.lt_div_mul_add (by omega)
      rw [hjt] at h1 h2
      rw [Finset.mem_Icc]
      omega
    have hIcc : (Finset.Icc (t * k + 1) (t * k + k)).card = k := by
      rw [Nat.card_Icc]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hIcc]; exact hge)
    apply hS'0
    refine ⟨t * k + 1, 1, one_pos, fun i hi => ?_⟩
    have hin : t * k + 1 + i * 1 ∈ Finset.Icc (t * k + 1) (t * k + k) := by
      rw [Finset.mem_Icc]
      omega
    rw [← heq] at hin
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp hin).1
  have hT : (S'.image (fun j => (j - 1) / k)).card ≤ (b - a + 1 + k - 1) / k := by
    have hsub : S'.image (fun j => (j - 1) / k) ⊆ Finset.range ((b - a + 1 + k - 1) / k) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hj1 := ((hmem j).mp hj).1
      rw [Finset.mem_range]
      have e : b - a + 1 + k - 1 = (b - a) + k := by omega
      rw [e, Nat.add_div_right _ (by omega : 0 < k)]
      have h3 : (j - 1) / k ≤ (b - a) / k := Nat.div_le_div_right (by omega)
      omega
    have h := Finset.card_le_card hsub
    rwa [Finset.card_range] at h
  have h1 := Finset.card_le_mul_card_image S' (k - 1) hfiber
  have h2 : k * ((b - a + 1 + k - 1) / k) ≤ b - a + 1 + k - 1 := Nat.mul_div_le _ _
  refine ⟨hcard, h1mem, hNmem, (apFree_iff (by omega)).mpr hS'0, ?_⟩
  calc k * S'.card ≤ k * ((k - 1) * ((b - a + 1 + k - 1) / k)) :=
        Nat.mul_le_mul_left k (h1.trans (Nat.mul_le_mul_left _ hT))
    _ = (k - 1) * (k * ((b - a + 1 + k - 1) / k)) := by ring
    _ ≤ (k - 1) * (b - a + 1 + k - 1) := Nat.mul_le_mul_left _ h2

end E142Trim

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1.H1 :=
  E142Trim.h1_main
