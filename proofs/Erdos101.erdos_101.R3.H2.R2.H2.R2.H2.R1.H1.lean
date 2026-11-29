import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R1
-- Credit: @rossallandahl
-- Reuses the complete proof in PR #62280 at cdf1705a4fd39d7c3d8a6498c5d9e55ff960c574.
-- Reparameterizing through the two equal-coordinate witnesses follows the line-determination
-- approach in the current proof by @DPS0340 (#49659). The ancestor's four_card and
-- Finset.biUnion_subset replace duplicate cardinality and inclusion proofs.
-- H1 := ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card

open EuclideanGeometry

-- A line through two distinct points a, b that carries two distinct points with the same
-- coordinate 0 is exactly a level set of that coordinate.
lemma OMA.axis_level (a b : ℝ²)
    (h : ∃ p q : ℝ², p ∈ affineSpan ℝ {a, b} ∧ q ∈ affineSpan ℝ {a, b} ∧ p ≠ q ∧ p 0 = q 0) :
    ∃ c : ℝ, ∀ x : ℝ², x ∈ affineSpan ℝ {a, b} ↔ x 0 = c := by
  obtain ⟨p, q, hp, hq, hne, hpq⟩ := h
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne]
  have hco : ∀ (r : ℝ) (i : Fin 2),
      (AffineMap.lineMap p q r : ℝ²) i = p i + r * (q i - p i) := by
    intro r i
    simp [AffineMap.lineMap_apply]
    ring
  have hd : q 0 - p 0 = 0 := sub_eq_zero.mpr hpq.symm
  have hu : q 1 - p 1 ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · exact hpq
    · exact (sub_eq_zero.mp h0).symm
  refine ⟨p 0, fun x => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [hco]
    rw [hd]
    ring
  · intro hx
    refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    rw [hco]
    fin_cases i
    all_goals first
      | (simp; rw [hd]; linarith)
      | (simp; field_simp; ring)
      | (simp; field_simp)
      | (simp; field_simp; linarith)

-- Such four-point lines are level sets of one coordinate, so two different ones share no point,
-- and each carries four points of S.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  intro S A hA
  have key : ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ A ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) →
      4 * B.card ≤ S.card := by
    intro B hB
    have hlev : ∀ L ∈ B, ∃ c : ℝ, ∀ x : ℝ², x ∈ L ↔ x 0 = c := by
      intro L hL
      obtain ⟨hLA, p, -, q, -, hrest⟩ := hB L hL
      obtain ⟨⟨a, -, b, -, -, rfl⟩, -⟩ := hA L hLA
      exact OMA.axis_level a b ⟨p, q, hrest⟩
    have hfour : ∀ L ∈ B, (S.filter (fun x => x ∈ L)).card = 4 := by
      intro L hL
      exact OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card (hA L (hB L hL).1)
    have hdisj : ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' →
        Disjoint (S.filter (fun x => x ∈ L)) (S.filter (fun x => x ∈ L')) := by
      intro L hL L' hL' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      apply hne
      obtain ⟨c, hc⟩ := hlev L hL
      obtain ⟨c', hc'⟩ := hlev L' hL'
      have h1 := (hc x).mp (Finset.mem_filter.mp hx).2
      have h2 := (hc' x).mp (Finset.mem_filter.mp hx').2
      have hcc : c = c' := h1.symm.trans h2
      ext y
      rw [hc, hc', hcc]
    have hsub : B.biUnion (fun L => S.filter (fun x => x ∈ L)) ⊆ S := by
      exact Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfour, Finset.sum_const,
      smul_eq_mul] at hcard
    omega
  exact key _ (fun L hL => Finset.mem_filter.mp hL)
