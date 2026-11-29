import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1

/-!
A pair of outer points determines at most one line through two inner strips.
The extraction uses only bounded coordinate multiplicities and uniqueness of
an edge through two vertices. The second claim concerns interpolation between
four separated graphs in the prescribed parallel directions.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R7
open OMA.R_Erdos101_erdos_101_R7_H2_R1 (vertical_fiber_le_four slope_fiber_le_four)

/-- Extraction in a linear four-uniform hypergraph with four bounded-multiplicity
real labels. In each label order, partition into consecutive blocks of size at
most n/k + 4, keeping ties together. Each pair in a block spoils at most one
edge, so for large k a positive density of edges survives all four partitions.
Pigeonhole the block indices of the four vertices in every order. To arrange
injectivity within the resulting classes, color the graph of equal-label pairs:
its maximum degree is at most twelve. Pigeonhole the four colors as well. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ {α ι : Type} (W : Finset α) (E : Finset ι) (v : ι → Finset α)
      (f : Fin 4 → α → ℝ), N ≤ W.card →
      (∀ i c, (W.filter (fun p => f i p = c)).card ≤ 4) →
      (∀ e ∈ E, v e ⊆ W ∧ (v e).card = 4) →
      (∀ e ∈ E, ∀ d ∈ E, ∀ p ∈ v e, ∀ q ∈ v e,
        p ∈ v d → q ∈ v d → p ≠ q → e = d) →
      η * (W.card : ℝ) ^ 2 ≤ E.card →
      ∃ (A : Fin 4 → Finset α) (D : Finset ι) (σ : Fin 4 → Equiv.Perm (Fin 4)),
        (∀ j, A j ⊆ W) ∧
        (∀ i j, Set.InjOn (f i) (A j : Set α)) ∧
        (σ 0 = Equiv.refl _) ∧
        (∀ (i j k : Fin 4), j < k →
          ∀ p ∈ A (σ i j), ∀ q ∈ A (σ i k), f i p < f i q) ∧
        D ⊆ E ∧ δ * (W.card : ℝ) ^ 2 ≤ D.card ∧
        ∀ e ∈ D, ∀ j, ∃ p ∈ A j, p ∈ v e

/-- The remaining incidence estimate counts pairs in two prescribed classes.
Their interpolating line must hit both other classes. Each class is a graph
over each of the four coordinates, and in each coordinate the four ranges
lie in disjoint intervals. The rich fibers are measured in the ambient set. -/
def H2 : Prop :=
  ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ N : ℕ,
    ∀ (W : Finset ℝ²) (lam : ℝ), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      lam ≠ 0 → lam ≠ 1 →
      let f : Fin 4 → ℝ² → ℝ := ![fun p => p 0, fun p => p 1,
        fun p => p 1 - p 0, fun p => p 1 - lam * p 0]
      (∀ i, ∃ C : Finset ℝ, η * (W.card : ℝ) ≤ C.card ∧
        ∀ c ∈ C, 3 ≤ (W.filter (fun p => f i p = c)).card) →
      ∀ A : Fin 4 → Finset ℝ², (∀ j, A j ⊆ W) →
        (∀ i j, Set.InjOn (f i) (A j : Set ℝ²)) →
        ∀ σ : Fin 4 → Equiv.Perm (Fin 4), σ 0 = Equiv.refl _ →
        (∀ (i j k : Fin 4), j < k →
          ∀ p ∈ A (σ i j), ∀ q ∈ A (σ i k), f i p < f i q) →
        ((((A 0) ×ˢ (A 3)).filter (fun z =>
          ∀ j ∈ ({1, 2} : Finset (Fin 4)), ∃ r ∈ A j,
            (z.2 0 - z.1 0) * (r 1 - z.1 1) =
            (z.2 1 - z.1 1) * (r 0 - z.1 0))).card : ℝ) < ε * (W.card : ℝ) ^ 2

lemma count_transversals (W : Finset ℝ²) (A : Fin 4 → Finset ℝ²)
    (D : Finset (AffineSubspace ℝ ℝ²))
    (hrich : ∀ L ∈ D, L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hne : ∀ p ∈ A 0, ∀ q ∈ A 3, p ≠ q)
    (hhit : ∀ L ∈ D, ∀ j, ∃ p ∈ A j, p ∈ L) :
    D.card ≤ (((A 0) ×ˢ (A 3)).filter (fun z =>
      ∀ j ∈ ({1, 2} : Finset (Fin 4)), ∃ r ∈ A j,
        (z.2 0 - z.1 0) * (r 1 - z.1 1) =
        (z.2 1 - z.1 1) * (r 0 - z.1 0))).card := by
  choose pt hA hL using fun (L : ↥D) (j : Fin 4) => hhit L L.property j
  let ends (L : ↥D) := (pt L 0, pt L 3)
  have hd (L : ↥D) := hne _ (hA L 0) _ (hA L 3)
  have hline (L : ↥D) : line[ℝ, pt L 0, pt L 3] = L.val :=
    line_through (hrich L L.property) (hL L 0) (hL L 3) (hd L)
  rw [← (Finset.card_attach : D.attach.card = D.card)]
  apply Finset.card_le_card_of_injOn ends
  · intro L _
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA L 0, hA L 3⟩, ?_⟩
    intro j _
    refine ⟨pt L j, hA L j, sub_eq_zero.mp ?_⟩
    apply (collinear_triple_iff_det_zero _ _ _).mp
    apply (mem_line_iff_collinear_triple (hd L)).mp
    rw [hline]
    exact hL L j
  · intro L _ M _ heq
    apply Subtype.ext
    calc L.val = line[ℝ, pt L 0, pt L 3] := (hline L).symm
         _ = line[ℝ, pt M 0, pt M 3] := by
           rw [show pt L 0 = pt M 0 from congrArg Prod.fst heq,
             show pt L 3 = pt M 3 from congrArg Prod.snd heq]
         _ = M.val := hline M

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R1.H2 := by
  intro hextract hbound η hη
  obtain ⟨δ, hδ, K, he⟩ := hextract η hη
  obtain ⟨N, hb⟩ := hbound η δ hη hδ
  refine ⟨max K N, ?_⟩
  intro W lam hsize hnc h0 h1 Cx Cy Cd Cl hx _ hy _ hd _ hl _ hfx hfy hfd hfl
  let f : Fin 4 → ℝ² → ℝ := ![fun p => p 0, fun p => p 1,
    fun p => p 1 - p 0, fun p => p 1 - lam * p 0]
  have cap (i : Fin 4) (c : ℝ) : (W.filter (fun p => f i p = c)).card ≤ 4 := by
    fin_cases i
    · exact vertical_fiber_le_four hnc c
    · simpa [f] using slope_fiber_le_four hnc 0 c
    · simpa [f] using slope_fiber_le_four hnc 1 c
    · exact slope_fiber_le_four hnc lam c
  have rich (i : Fin 4) : ∃ C : Finset ℝ, η * (W.card : ℝ) ≤ C.card ∧
      ∀ c ∈ C, 3 ≤ (W.filter (fun p => f i p = c)).card := by
    fin_cases i
    · exact ⟨Cx, hx, fun c hc => (hfx c hc).1⟩
    · exact ⟨Cy, hy, fun c hc => (hfy c hc).1⟩
    · exact ⟨Cd, hd, fun c hc => (hfd c hc).1⟩
    · exact ⟨Cl, hl, fun c hc => (hfl c hc).1⟩
  let E := (four_lines_finite W).toFinset
  let v (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  have memE (L) : L ∈ E ↔ L ∈ linesWithPointsFor 4 (W : Set ℝ²) := Set.Finite.mem_toFinset _
  by_contra! hlarge
  have hcount : η * (W.card : ℝ) ^ 2 ≤ E.card := by
    simpa [E, Set.ncard_eq_toFinset_card _ (four_lines_finite W)] using hlarge
  obtain ⟨A, D, σ, hsub, hinj, hσ, hsep, hDE, hD, hhit⟩ :=
    he W E v f (le_trans (le_max_left _ _) hsize) cap
      (fun L hL => ⟨Finset.filter_subset _ _, four_points ((memE L).mp hL)⟩)
      (by
        intro L hL M hM p hp q hq hp' hq' hpq
        exact (line_through ((memE L).mp hL) (Finset.mem_filter.mp hp).2
          (Finset.mem_filter.mp hq).2 hpq).symm.trans
            (line_through ((memE M).mp hM) (Finset.mem_filter.mp hp').2
              (Finset.mem_filter.mp hq').2 hpq)) hcount
  have hdistinct : ∀ p ∈ A 0, ∀ q ∈ A 3, p ≠ q := by
    intro p hp q hq heq
    subst q
    have hlt := hsep 0 0 3 (by decide)
    rw [hσ] at hlt
    exact (lt_irrefl _) (hlt p hp p hq)
  have hc := count_transversals W A D (fun L hL => (memE L).mp (hDE hL)) hdistinct (by
    intro L hL j
    obtain ⟨p, hp, hv⟩ := hhit L hL j
    exact ⟨p, hp, (Finset.mem_filter.mp hv).2⟩)
  have hsmall := hb W lam (le_trans (le_max_right _ _) hsize) hnc h0 h1 rich A hsub hinj σ hσ hsep
  exact (not_lt_of_ge (hD.trans (Nat.cast_le.mpr hc))) hsmall

end OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2
