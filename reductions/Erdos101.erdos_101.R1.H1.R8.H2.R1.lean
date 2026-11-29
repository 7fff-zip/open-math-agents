import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8

/-!
Double counting turns the degree bound on marked points into a density bound
for four-point lines. After extraction into four ordered strips, each retained
line is determined by its two outer endpoints, and its mark lies in a fixed strip.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R1 (four_lines_finite four_points line_through)

/-- Extract one ordered pattern of four vertical strips and one position for a
marked point. To obtain the pattern, cut the x-coordinates into nearly equal
blocks without splitting ties. Each block of size b spoils at most b choose 2
lines by containing a repeated hit. Pigeonhole the surviving lines by their
four block indices and the position of a mark. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ,
    ∀ (S T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) →
      δ * (S.card : ℝ)^2 ≤ C.card →
      ∃ (A : Fin 4 → Finset ℝ²) (k : Fin 4) (B : Finset (AffineSubspace ℝ ℝ²)),
        (∀ i, A i ⊆ S) ∧ A k ⊆ T ∧
        (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0 < q 0) ∧ B ⊆ C ∧
        β * (S.card : ℝ)^2 ≤ B.card ∧ ∀ L ∈ B, ∀ i, ∃ p ∈ A i, p ∈ L

/-- Inverse problem for four ordered point sets. Test only pairs of outer
endpoints. A pair qualifies if its secant meets each of the two inner sets.
The capture is required in a prescribed one of the four sets. -/
def H2 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (A : Fin 4 → Finset ℝ²) (k : Fin 4), N ≤ n →
      (Finset.univ.biUnion A).card ≤ n →
      NonCollinearFor 5 ((Finset.univ.biUnion A : Finset ℝ²) : Set ℝ²) →
      (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0 < q 0) →
      β * (n : ℝ)^2 ≤ (((A 0 ×ˢ A 3).filter fun e =>
        (∃ p ∈ A 1, p ∈ line[ℝ, e.1, e.2]) ∧
        (∃ q ∈ A 2, q ∈ line[ℝ, e.1, e.2])).card : ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * n ≤ ((A k).filter (fun p => eval (fun i => p i) F = 0)).card

lemma marked_line_count (S T : Finset ℝ²) (hTS : T ⊆ S) (D : ℕ)
    (hdeg : ∀ p ∈ T, D ≤ ((four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card) :
    let C := (four_lines_finite S).toFinset.filter (fun L => ∃ p ∈ T, p ∈ L)
    T.card * D ≤ C.card * 4 := by
  intro C
  have stars (p) (hp : p ∈ T) : D ≤ (C.filter (fun L => p ∈ L)).card := by
    apply (hdeg p hp).trans
    apply Finset.card_le_card
    intro L hL
    obtain ⟨hLS, hpL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLS, p, hp, hpL⟩, hpL⟩
  calc
    T.card * D = ∑ _p ∈ T, D := by simp
    _ ≤ ∑ p ∈ T, (C.filter (fun L => p ∈ L)).card := Finset.sum_le_sum stars
    _ = ∑ L ∈ C, (T.filter (fun p => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
    _ ≤ ∑ _L ∈ C, 4 := by
      apply Finset.sum_le_sum
      intro L hL
      have hfour := four_points ((four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1)
      exact (Finset.card_le_card (Finset.filter_subset_filter (fun p => p ∈ L) hTS)).trans hfour.le
    _ = C.card * 4 := by simp

lemma endpoint_pair_count {S : Finset ℝ²} (A : Fin 4 → Finset ℝ²)
    (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsep : ∀ p ∈ A 0, ∀ q ∈ A 3, p 0 < q 0)
    (hhit : ∀ L ∈ B, ∀ i, ∃ p ∈ A i, p ∈ L) :
    B.card ≤ ((A 0 ×ˢ A 3).filter fun e =>
      (∃ p ∈ A 1, p ∈ line[ℝ, e.1, e.2]) ∧
      (∃ q ∈ A 2, q ∈ line[ℝ, e.1, e.2])).card := by
  let point (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ² :=
    if h : L ∈ B then (hhit L h i).choose else 0
  have spec L (hL : L ∈ B) i : point L i ∈ A i ∧ point L i ∈ L := by
    simpa [point, hL] using (hhit L hL i).choose_spec
  have secant L (hL : L ∈ B) : line[ℝ, point L 0, point L 3] = L := by
    apply line_through (hB L hL) (spec L hL 0).2 (spec L hL 3).2
    intro heq
    have hx := hsep _ (spec L hL 0).1 _ (spec L hL 3).1
    rw [heq] at hx
    exact lt_irrefl _ hx
  apply Finset.card_le_card_of_injOn (fun L => (point L 0, point L 3))
  · intro L hL
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(spec L hL 0).1, (spec L hL 3).1⟩, ?_⟩
    change (∃ p ∈ A 1, p ∈ line[ℝ, point L 0, point L 3]) ∧
      (∃ q ∈ A 2, q ∈ line[ℝ, point L 0, point L 3])
    rw [secant L hL]
    exact ⟨hhit L hL 1, hhit L hL 2⟩
  · intro L hL M hM heq
    obtain ⟨h0, h3⟩ := Prod.mk.inj heq
    rw [← secant L hL, h0, h3, secant M hM]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R8.H2 := by
  intro hstrips hcurve τ η hτ hη
  let δ := η * τ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨β, hβ, N₁, extract⟩ := hstrips δ hδ
  obtain ⟨d, c, hc, N₂, capture⟩ := hcurve β hβ
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro S T x₀ y₀ D hN hTS hfive _ _ _ _ _ hT hD _ hdeg _ _
  let C := (four_lines_finite S).toFinset.filter (fun L => ∃ p ∈ T, p ∈ L)
  have hC L (hL : L ∈ C) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hL
    exact ⟨(four_lines_finite S).mem_toFinset.mp hm, ht⟩
  have hcount : (T.card : ℝ) * D ≤ (C.card : ℝ) * 4 := by
    exact_mod_cast marked_line_count S T hTS D (fun p hp => (hdeg p hp).1)
  have hprod := mul_le_mul hT hD (mul_nonneg hτ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hdense : δ * (S.card : ℝ)^2 ≤ C.card := by
    dsimp [δ]
    nlinarith only [hprod, hcount]
  obtain ⟨A, k, B, hAS, hmark, horder, hBC, hsize, hhit⟩ :=
    extract S T C ((le_max_left _ _).trans hN) hTS hfive hC hdense
  have hsub : Finset.univ.biUnion A ⊆ S := Finset.biUnion_subset.mpr fun i _ => hAS i
  have hpairs := endpoint_pair_count A B (fun L hL => (hC L (hBC hL)).1)
    (horder 0 3 (by decide)) hhit
  obtain ⟨F, hF, hFd, hcap⟩ := capture S.card A k ((le_max_right _ _).trans hN)
    (Finset.card_le_card hsub) (NonCollinearFor.subset (Finset.coe_subset.mpr hsub) hfive)
    horder (hsize.trans (by exact_mod_cast hpairs))
  refine ⟨F, hF, hFd, hcap.trans ?_⟩
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter (fun p : ℝ² => eval (fun i => p i) F = 0) hmark)

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1
