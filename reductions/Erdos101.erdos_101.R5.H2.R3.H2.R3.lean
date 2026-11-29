import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3

/-!
View the four points of each marked line as an edge-disjoint copy of the
complete graph on four vertices. Graph removal forces many further copies.
Only cubically many ordered copies can have three vertices in a single
block. The remaining copies give quadrangles with six distinct rich sides.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3

open EuclideanGeometry
open scoped Classical Finset

/-- Marked clique removal for linear four-uniform incidence systems.
Use four disjoint vertex classes, placing a marked representative in the
first class. A random partition retains a constant fraction of the blocks.
Partite clique removal then gives quartically many transversal copies. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ {α β : Type} (V W : Finset α) (A : Finset β) (r : α → β → Prop),
      N ≤ V.card → ρ * (V.card : ℝ) ^ 2 ≤ A.card →
      (∀ b ∈ A, (V.filter (fun x => r x b)).card = 4 ∧ ∃ x ∈ W, x ∈ V ∧ r x b) →
      (∀ b ∈ A, ∀ c ∈ A, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
        r x b → r y b → r x c → r y c → b = c) →
      ∃ F : Finset (Fin 4 → α), η * (V.card : ℝ) ^ 4 ≤ F.card ∧
        ∀ f ∈ F, Function.Injective f ∧ (∀ i, f i ∈ V) ∧ f 0 ∈ W ∧
          ∀ i j, i < j → ∃ b ∈ A, r (f i) b ∧ r (f j) b ∧
            ∀ k, k ≠ i → k ≠ j → ¬ r (f k) b

/-- Sparse count of quadrangles in the marked secant graph. Every side is
a four-point line meeting the marked set and avoiding all four original
foci. The other two quadrangle vertices must lie off that side. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q : Fin 4 → ℝ², (∀ i, q i ∈ V) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
      (∀ p ∈ W, (∀ i j, i ≠ j → p ∉ line[ℝ, q i, q j]) ∧
        ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ i, Set.InjOn (fun p : ℝ² => line[ℝ, q i, p]) (W : Set ℝ²)) →
      ∀ F : Finset (Fin 4 → ℝ²),
        (∀ f ∈ F, Function.Injective f ∧ (∀ i, f i ∈ V) ∧ f 0 ∈ W ∧
          ∀ i j, i < j →
            let L := line[ℝ, f i, f j]
            L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∃ p ∈ W, p ∈ L) ∧
              (∀ a, q a ∉ L) ∧ ∀ k, k ≠ i → k ≠ j → f k ∉ L) →
        (F.card : ℝ) < η * (V.card : ℝ) ^ 4

lemma marked_line_count {V W : Finset ℝ²} {δ : ℝ} (hWV : W ⊆ V)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hdeg : ∀ p ∈ W, δ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) :
    W.card * (δ * (V.card : ℝ)) ≤ 4 * (A.card : ℝ) := by
  classical
  have hsum : (∑ p ∈ W, (A.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ A, (W.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  have hcap : (∑ L ∈ A, (W.filter (fun p => p ∈ L)).card) ≤ ∑ _L ∈ A, 4 := by
    apply Finset.sum_le_sum
    intro L hL
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hWV)).trans_eq
      (R_Erdos101_erdos_101_R5.four_points (hfour L hL))
  calc
    _ = ∑ _p ∈ W, δ * (V.card : ℝ) := by simp
    _ ≤ ∑ p ∈ W, ((A.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum hdeg
    _ ≤ 4 * (A.card : ℝ) := by
      have h := hsum.le.trans hcap
      simp only [Finset.sum_const, smul_eq_mul] at h
      rw [mul_comm]
      exact_mod_cast h

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3.H2 := by
  classical
  intro extract sparse δ hδ
  obtain ⟨η, hη, N, hN⟩ := extract (δ ^ 2 / 4) (by positivity)
  obtain ⟨M, hM⟩ := sparse η hη
  refine ⟨max N M, ?_⟩
  intro V W hn hWV hnc q h0 h1 h2 hx hy hxy hq htri hweb _ hcard hdeg
  by_contra! hlarge
  let A := (R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
    (fun L => (∃ p ∈ W, p ∈ L) ∧ ∀ i, q i ∉ L)
  have memA (L) : L ∈ A ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (∃ p ∈ W, p ∈ L) ∧ ∀ i, q i ∉ L := by simp [A]
  have hcount := marked_line_count (δ := δ) (A := A) hWV
    (fun L hL => ((memA L).mp hL).1) (by
      intro p hp
      obtain ⟨P, hP, hlines⟩ := hdeg p hp
      apply hP.trans
      exact_mod_cast Finset.card_le_card (show P ⊆ A.filter (fun L => p ∈ L) from by
        intro L hL
        obtain ⟨hpL, hfour, havoid⟩ := hlines L hL
        exact Finset.mem_filter.mpr ⟨(memA L).mpr ⟨hfour, ⟨p, hp, hpL⟩, havoid⟩, hpL⟩))
  have hdense : δ ^ 2 / 4 * (V.card : ℝ) ^ 2 ≤ A.card := by
    have h := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ δ * (V.card : ℝ) by positivity)
    linarith
  obtain ⟨F, hF, hcopies⟩ := hN V W A (fun p L => p ∈ L)
    ((le_max_left ..).trans hn) hdense (by
      intro L hL
      obtain ⟨hfour, ⟨p, hp, hpL⟩, _⟩ := (memA L).mp hL
      exact ⟨R_Erdos101_erdos_101_R5.four_points hfour, p, hp, hWV hp, hpL⟩) (by
      intro L hL M hM x _ y _ hxy hxL hyL hxM hyM
      exact (R_Erdos101_erdos_101_R5.line_through ((memA L).mp hL).1 hxL hyL hxy).symm.trans
        (R_Erdos101_erdos_101_R5.line_through ((memA M).mp hM).1 hxM hyM hxy))
  apply (not_lt_of_ge hF)
  apply hM V W ((le_max_right ..).trans hn) hWV hnc q hq htri
    (fun p hp => (hweb p hp).2.2.2) (fun i => Finset.card_image_iff.mp (hcard i)) F
  intro f hf
  obtain ⟨hinj, hv, hw, hsides⟩ := hcopies f hf
  refine ⟨hinj, hv, hw, ?_⟩
  intro i j hij
  obtain ⟨L, hL, hi, hj, hoff⟩ := hsides i j hij
  obtain ⟨hfour, hmark, hav⟩ := (memA L).mp hL
  dsimp only
  rw [R_Erdos101_erdos_101_R5.line_through hfour hi hj (hinj.ne hij.ne)]
  exact ⟨hfour, hmark, hav, hoff⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3
