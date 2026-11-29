import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6

/-!
# Packing common four-point pencils and deleting their internal secants

We pack the configurations at the interpolation anchors into disjoint blocks.
Only linearly many four-point lines can use two points in one block. Deleting
those lines preserves large pencils at a positive fraction of the marked
points, so curve capture may assume that the surviving lines cross the blocks
at most once.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

/-- Pack common neighbours so that each retained neighbour and all its
companions on the anchor lines occupy a set disjoint from the corresponding
sets for the other retained neighbours.

For a list of length `m`, discard the neighbours on lines joining two
distinct anchors. Each such line which meets the neighbour set has exactly
four points of `S`, so at most `4 * m^2` neighbours are discarded. At a
remaining neighbour the anchor lines meet only at that neighbour and have
two companion points each. The resulting set of points other than the
anchors has size at most `1 + 2 * m`. A point is the centre of at most one
such set and belongs to at most three of them as a companion for each
anchor. Thus a greedy packing step removes at most
`(1 + 2 * m) * (1 + 3 * m)` candidates. -/
def H1 : Prop :=
  ∀ D : ℕ, 0 < D → ∀ (S W : Finset ℝ²) (as : List ℝ²),
    8 * D * as.length^2 ≤ S.card →
    (∀ a ∈ as, a ∈ S) → W ⊆ S → S.card ≤ D * W.card →
    (∀ a ∈ as, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ U : Finset ℝ², U ⊆ W ∧
      S.card ≤ D * (2 * ((1 + 2 * as.length) * (1 + 3 * as.length))) * U.card ∧
      ∃ f : ℝ² → ℝ² → Fin 2 → ℝ²,
        (∀ a ∈ as, ∀ w ∈ U, ∀ i,
          f a w i ∈ S ∧ f a w i ∉ U ∧ f a w i ∉ as ∧ f a w i ∈ line[ℝ, a, w]) ∧
        Set.InjOn (fun t : ℝ² × ℝ² × Fin 2 => f t.1 t.2.1 t.2.2)
          ((as.toFinset : Set ℝ²) ×ˢ ((U : Set ℝ²) ×ˢ Set.univ))

/-- Curve capture with packed anchor configurations. After removing the
anchors, the four-point pencils supply a disjoint family of blocks, each
containing its centre and two distinct companions per anchor. Each surviving
line in a marked pencil meets every block at most once.

The packing loss is at most `16^(m+1)` for `m` anchors. Thus replacing
`k` by `16*k` in the original density bound absorbs the packing loss.
The marked points together with the anchors still have large pencils, and
discarding the finitely many anchors costs at most `m` roots. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k → ∃ d e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S M : Finset ℝ², N ≤ S.card → M ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → η * S.card ≤ M.card →
      ∀ (as : List ℝ²) (U : Finset ℝ²) (f : ℝ² → ℝ² → Fin 2 → ℝ²),
        as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) →
        (∀ a ∈ as, a ∈ S) →
        (∀ a ∈ as, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, a ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
          (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) →
        U ⊆ S →
        S.card ≤ (2*k)*(4*k)^as.length *
          (2 * ((1 + 2 * as.length) * (1 + 3 * as.length))) * U.card →
        (∀ a ∈ as, ∀ w ∈ U, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ a ∈ as, ∀ w ∈ U, ∀ i,
          f a w i ∈ S ∧ f a w i ∉ U ∧ f a w i ∉ as ∧ f a w i ∈ line[ℝ, a, w]) →
        Set.InjOn (fun t : ℝ² × ℝ² × Fin 2 => f t.1 t.2.1 t.2.2)
          ((as.toFinset : Set ℝ²) ×ˢ ((U : Set ℝ²) ×ˢ Set.univ)) →
        (∀ p ∈ M, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ w ∈ U,
              let block := insert w ((as.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).image
                (fun v => f v.1 w v.2))
              (block.filter (fun q => q ∈ L)).card ≤ 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
          c * S.card ≤ (M.filter fun p => eval (fun i => p i) F = 0).card

/-- Every line meeting a block twice is determined by a pair in that block. -/
lemma few_block_secants {S U : Finset ℝ²} (hUS : U ⊆ S)
    (Q : ℝ² → Finset ℝ²) (b : ℕ) (hQ : ∀ w ∈ U, (Q w).card ≤ b) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), A.card ≤ b^2 * S.card ∧
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), L ∉ A →
        ∀ w ∈ U, ((Q w).filter (fun p => p ∈ L)).card ≤ 1 := by
  let code (w : ℝ²) := (Q w ×ˢ Q w).image
    (fun v : ℝ² × ℝ² => line[ℝ, v.1, v.2])
  let candidates := U.biUnion code
  let A := candidates.filter (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hc (w : ℝ²) (hw : w ∈ U) : (code w).card ≤ b^2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (hQ w hw) (hQ w hw)
  refine ⟨A, ?_, fun L hL => (Finset.mem_filter.mp hL).2, ?_⟩
  · calc
      A.card ≤ candidates.card := Finset.card_filter_le ..
      _ ≤ ∑ w ∈ U, (code w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ U, b^2 := Finset.sum_le_sum hc
      _ = b^2 * U.card := by simp [mul_comm]
      _ ≤ b^2 * S.card := Nat.mul_le_mul_left _ (Finset.card_le_card hUS)
  · intro L hL hLA w hw
    by_contra! hmany
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hmany
    obtain ⟨hpQ, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqQ, hqL⟩ := Finset.mem_filter.mp hq
    apply hLA
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩, hL⟩
    exact Finset.mem_image.mpr
      ⟨(p,q), Finset.mem_product.mpr ⟨hpQ, hqQ⟩, line_through hL hpL hqL hpq⟩

/-- A linear-sized exceptional family cannot remove half the lines from
the pencils of more than half the marked points, for large enough sets. -/
lemma retain_pencils {S T : Finset ℝ²} (hTS : T ⊆ S)
    {τ : ℝ} (hτ : 0 < τ) (hSn : 0 < S.card) (hT : τ * S.card ≤ T.card)
    {A : Finset (AffineSubspace ℝ ℝ²)} {K : ℕ}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hcard : A.card ≤ K * S.card) (hsize : 16 * (K : ℝ) ≤ τ^2 * S.card)
    (hstars : ∀ p ∈ T, ∃ P : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ P.card ∧
      ∀ L ∈ P, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ M : Finset ℝ², M ⊆ T ∧ (τ/2) * S.card ≤ M.card ∧
      ∀ p ∈ M, ∃ P : Finset (AffineSubspace ℝ ℝ²), (τ/2) * S.card ≤ P.card ∧
        ∀ L ∈ P, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ L ∉ A := by
  let hits (p : ℝ²) := A.filter (fun L => p ∈ L)
  let many := T.filter (fun p => (τ/2) * S.card < ((hits p).card : ℝ))
  have hmanyT : many ⊆ T := Finset.filter_subset ..
  have hsum : (∑ p ∈ many, (hits p).card) ≤ 4 * A.card := by
    rw [show (∑ p ∈ many, (hits p).card) = ∑ L ∈ A, (many.filter (fun p => p ∈ L)).card from
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm]
    calc
      _ ≤ ∑ _L ∈ A, 4 := Finset.sum_le_sum fun L hL =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (hmanyT.trans hTS))).trans_eq
          (four_points (hA L hL))
      _ = _ := by simp [mul_comm]
  have hcost : (many.card : ℝ) * ((τ/2) * S.card) ≤ 4 * (K : ℝ) * S.card := by
    calc
      _ = ∑ _p ∈ many, (τ/2) * (S.card : ℝ) := by simp
      _ ≤ ∑ p ∈ many, ((hits p).card : ℝ) := Finset.sum_le_sum fun p hp =>
        (Finset.mem_filter.mp hp).2.le
      _ ≤ 4 * (A.card : ℝ) := by exact_mod_cast hsum
      _ ≤ 4 * (K : ℝ) * S.card := by
        have hreal : (A.card : ℝ) ≤ (K : ℝ) * S.card := by exact_mod_cast hcard
        linarith
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hSn
  have hmany : (many.card : ℝ) ≤ (τ/2) * S.card := by
    by_contra! hlarge
    have hprod := mul_lt_mul_of_pos_right hlarge (mul_pos (half_pos hτ) hn)
    have hscale := mul_le_mul_of_nonneg_right hsize hn.le
    nlinarith only [hprod, hscale, hcost]
  let M := T \ many
  refine ⟨M, Finset.sdiff_subset, ?_, ?_⟩
  · have hsum : (M.card : ℝ) + many.card = T.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hmanyT
    linarith
  · intro p hp
    obtain ⟨hpT, hpbad⟩ := Finset.mem_sdiff.mp hp
    have hhit : ((hits p).card : ℝ) ≤ (τ/2) * S.card :=
      le_of_not_gt (fun h => hpbad (Finset.mem_filter.mpr ⟨hpT,h⟩))
    obtain ⟨P, hP, hPL⟩ := hstars p hpT
    refine ⟨P \ A, ?_, ?_⟩
    · have hsub : P ⊆ (P \ A) ∪ hits p := by
        intro L hL
        by_cases hLA : L ∈ A
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLA, (hPL L hL).1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL,hLA⟩)
      have hsum : (P.card : ℝ) ≤ (P \ A).card + (hits p).card := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
      linarith
    · intro L hL
      obtain ⟨hLP,hLA⟩ := Finset.mem_sdiff.mp hL
      exact ⟨(hPL L hLP).1, (hPL L hLP).2, hLA⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6.H2 := by
  intro pack capture τ hτ k hk
  obtain ⟨d, e, c, hc, N, hcapture⟩ := capture (τ/2) (half_pos hτ) k hk
  let m := Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d)
  let D := (2*k)*(4*k)^m
  let b := 1 + 2*m
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * (b^2 : ℕ) / τ^2)
  have hn' : 16 * ((b^2 : ℕ) : ℝ) < (n : ℝ) * τ^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hτ)).mp hn
  refine ⟨d, e, c, hc, max (max N (8 * D * m^2)) (max 1 n), ?_⟩
  intro S T hN hTS hfive hdense hstars hanchors
  obtain ⟨as, hlen, has, hdet, W, hWS, hW, hlines⟩ := hanchors
  have hlen' : as.length = m := hlen
  have hsize : 8 * D * as.length^2 ≤ S.card := by
    rw [hlen']
    omega
  have hpos : 0 < S.card := by omega
  have hns : (n : ℝ) ≤ S.card := by exact_mod_cast (show n ≤ S.card by omega)
  have hlarge : 16 * ((b^2 : ℕ) : ℝ) ≤ τ^2 * S.card := by
    rw [mul_comm (τ^2)]
    exact hn'.le.trans (mul_le_mul_of_nonneg_right hns (sq_nonneg τ))
  have hW' : S.card ≤ D * W.card := by simpa only [D, hlen'] using hW
  obtain ⟨U, hUW, hU, f, hf, hinj⟩ :=
    pack D hD S W as hsize (fun a ha => hTS (has a ha)) hWS hW' hlines
  let Q (w : ℝ²) := insert w ((as.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).image
    (fun v => f v.1 w v.2))
  have hQ (w : ℝ²) (_ : w ∈ U) : (Q w).card ≤ b := by
    have hprod : (as.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).card ≤ 2*m := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← hlen']
      exact Nat.mul_le_mul_left _ (List.toFinset_card_le as)
    change (Q w).card ≤ 1 + 2*m
    dsimp only [Q]
    exact (Finset.card_insert_le _ _).trans
      (by have hi := (Finset.card_image_le (f := fun v => f v.1 w v.2)).trans hprod; omega)
  obtain ⟨A, hA, hfour, havoid⟩ := few_block_secants (hUW.trans hWS) Q b hQ
  obtain ⟨M, hMT, hM, hMpencils⟩ :=
    retain_pencils hTS hτ hpos hdense hfour hA hlarge hstars
  have hanchorPencils (a : ℝ²) (ha : a ∈ as) :
      ∃ P : Finset (AffineSubspace ℝ ℝ²), (τ/2) * S.card ≤ P.card ∧
        ∀ L ∈ P, a ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    obtain ⟨P, hP, hlinesP⟩ := hstars a (has a ha)
    exact ⟨P, (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hP, hlinesP⟩
  obtain ⟨F, hF, hdeg, hroots⟩ :=
    hcapture S M (by omega) (hMT.trans hTS) hfive hM as U f hlen
      (fun a ha => hTS (has a ha)) hanchorPencils hdet (hUW.trans hWS)
      (by simpa only [D, hlen'] using hU)
      (fun a ha w hw => hlines a ha w (hUW hw)) hf hinj (by
        intro p hp
        obtain ⟨P, hP, hlinesP⟩ := hMpencils p hp
        refine ⟨P, hP, ?_⟩
        intro L hL
        obtain ⟨hpL, hLf, hLA⟩ := hlinesP L hL
        exact ⟨hpL, hLf, havoid L hLf hLA⟩)
  exact ⟨F, hF, hdeg, hroots.trans (by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hMT))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3
