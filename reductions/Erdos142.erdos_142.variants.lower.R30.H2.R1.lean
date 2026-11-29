import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30

/-! A monochromatic progression in a cover by translates pulls back to a
progression of the same common difference in the original dense set. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1

open Erdos142 Filter Real

/-- A quantitative van der Waerden bound, in the equivalent formulation by covers.
Assigning each point to one covering set converts a cover into a coloring. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, (m : ℝ) ≤ (log N) ^ 4 → ∀ B : Fin m → Set ℕ,
      (∀ x ∈ Finset.Icc 1 N, ∃ c, x ∈ B c) →
      ∃ c a d, 0 < d ∧ ∀ j < k, a + j * d ∈ B c

/-- Cover the interval by translates of a dense set. The shift is encoded with
offset N to allow either sign. For each x there are A.card successful shifts
among 2N choices, so independent sampling gives the logarithmic covering cost. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (N : ℝ) / (log N) ^ 2 < A.card →
    ∃ m : ℕ, (m : ℝ) ≤ (log N) ^ 4 ∧ ∃ shift : Fin m → ℕ,
      ∀ x ∈ Finset.Icc 1 N, ∃ c, ∃ y ∈ A, x + shift c = y + N

lemma excludes_progression {k a d : ℕ} {A : Finset ℕ} (hk : 1 < k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ j < k, a + j * d ∈ A) : False := by
  let f (j : ℕ) := a + j * d
  let T := (Finset.range k).image f
  have hinj : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact hterms j (Finset.mem_range.mp hj)
  have hle := hfree _ hsub ⟨a, d, by simp [hcard], by ext x; simp [T, f]⟩
  exact (show (1 : ℕ∞) < k by exact_mod_cast hk).not_ge hle

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let cards : Set ℕ := {s | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = s}
  have hzero : 0 ∈ cards := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro S hS hAP
    have he : S = ∅ := Set.subset_empty_iff.mp (by simpa using hS)
    subst S
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)) hAP).elim
  have hb : BddAbove cards := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hfree, hcard⟩ := Nat.sSup_mem ⟨0, hzero⟩ hb
  exact ⟨A, hA, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30.H2 := by
  intro hRamsey hCover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  filter_upwards [hRamsey k hk hres, hCover] with N hR hC
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by omega : 1 < k) N
  rw [← hcard]
  by_contra! hlarge
  obtain ⟨m, hm, shift, hshift⟩ := hC A hA hlarge
  let B (c : Fin m) : Set ℕ := {x | ∃ y ∈ A, x + shift c = y + N}
  obtain ⟨c, a, d, hd, hterms⟩ := hR m hm B hshift
  obtain ⟨b, _, hb⟩ := hterms 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hb
  apply excludes_progression (a := b) (by omega) hfree hd
  intro j hj
  obtain ⟨y, hy, he⟩ := hterms j hj
  rwa [show b + j * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1
