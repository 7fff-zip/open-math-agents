import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1

/-! A reduction to four-point transversals with sixteen separate anchor classes. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite four_points)

/-- Choose ordered endpoints for the two secants at each point. A given anchor
occurs at at most twice the number of anchors many points, by injectivity of
the secants. A pair sharing an anchor determines at most one exceptional line. -/
def H1 : Prop :=
  ∀ (V B : Finset ℝ²) (f g : ℝ² → AffineSubspace ℝ ℝ²),
    Disjoint V B → Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
    (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
    (∀ M ∈ V.image f ∪ V.image g, ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ M = line[ℝ,u,v]) →
    ∃ a : ℝ² → Fin 4 → ℝ²,
      (∀ p ∈ V, (∀ j, a p j ∈ B) ∧ f p = line[ℝ,a p 0,a p 1] ∧
        g p = line[ℝ,a p 2,a p 3]) ∧
      let A := (four_lines_finite V).toFinset
      (A.filter (fun L => ¬ Set.InjOn (fun x : ℝ² × Fin 4 => a x.1 x.2)
        {x | x.1 ∈ V ∧ x.1 ∈ L})).card ≤ 8 * B.card * V.card

/-- Randomly assigning sixteen colors preserves each edge with probability
at least sixteen to the power minus sixteen, by prescribing its sixteen labels. -/
def H2 : Prop :=
  ∀ {α β ι : Type} (A : Finset ι) (E : ι → Finset α) (a : α → Fin 4 → β),
    (∀ i ∈ A, (E i).card = 4 ∧ Set.InjOn (fun x : α × Fin 4 => a x.1 x.2)
      {x | x.1 ∈ E i}) →
    ∃ c : β → Fin 4 × Fin 4, ∃ T ⊆ A,
      A.card ≤ 16^16 * T.card ∧
      ∀ i ∈ T, ∀ r : Fin 4, ∃ p ∈ E i, ∀ j, c (a p j) = (r,j)

/-- Transversal line estimate for sixteen disjoint anchor classes. Points of
type r are intersections of secants joining classes (r,0) to (r,1) and
(r,2) to (r,3). Only lines meeting all four types are counted. -/
def H3 : Prop :=
  ∀ K s : ℕ, ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card →
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    ∀ (a : ℝ² → Fin 4 → ℝ²) (c : ℝ² → Fin 4 × Fin 4)
      (T : Finset (AffineSubspace ℝ ℝ²)),
      let f := fun p => line[ℝ,a p 0,a p 1]
      let g := fun p => line[ℝ,a p 2,a p 3]
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, (∀ j, a p j ∈ B) ∧ p ∈ f p ∧ p ∈ g p) →
      (∀ L ∈ T, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∀ r : Fin 4, ∃ p ∈ V, p ∈ L ∧ ∀ j, c (a p j) = (r,j)) →
      s * T.card < V.card ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1.H2 := by
  classical
  intro clean color transversal K d
  obtain ⟨N, hN⟩ := transversal K (8 * d * 16^16)
  refine ⟨max N ((64*d)^2 * K + 1), ?_⟩
  intro V B hn hdis hnc hb f g hf hg hfg hp hsec
  let A := (four_lines_finite V).toFinset
  let E := fun L : AffineSubspace ℝ ℝ² => V.filter (fun p => p ∈ L)
  obtain ⟨a, ha, hex⟩ := clean V B f g hdis hf hg hfg hp hsec
  let good := fun L : AffineSubspace ℝ ℝ² => Set.InjOn (fun x : ℝ² × Fin 4 => a x.1 x.2)
    {x | x.1 ∈ V ∧ x.1 ∈ L}
  change (A.filter (fun L => ¬ good L)).card ≤ 8 * B.card * V.card at hex
  have hline {L} (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    (Set.Finite.mem_toFinset _).mp hL
  obtain ⟨c,T,hT,hcount,hcolor⟩ := color (A.filter good) E a (by
    intro L hL
    obtain ⟨hLA,hgL⟩ := Finset.mem_filter.mp hL
    exact ⟨four_points (hline hLA), by simpa [E, good] using hgL⟩)
  let F := fun p => line[ℝ,a p 0,a p 1]
  let G := fun p => line[ℝ,a p 2,a p 3]
  have heF : Set.EqOn f F V := fun p hp => (ha p hp).2.1
  have heG : Set.EqOn g G V := fun p hp => (ha p hp).2.2
  have hsmall := hN V B ((le_max_left _ _).trans hn) hdis hnc hb a c T
    (by intro p hp q hq he; exact hf hp hq ((heF hp).trans (he.trans (heF hq).symm)))
    (by intro p hp q hq he; exact hg hp hq ((heG hp).trans (he.trans (heG hq).symm)))
    (by change Disjoint (V.image F) (V.image G)
        rwa [← Finset.image_congr (f := f) (g := F) (fun _ h => heF h),
          ← Finset.image_congr (f := g) (g := G) (fun _ h => heG h)])
    (by intro p h
        change (∀ j, a p j ∈ B) ∧ p ∈ F p ∧ p ∈ G p
        rw [← heF h, ← heG h]
        exact ⟨(ha p h).1, hp p h⟩)
    (by intro L hL
        refine ⟨hline (Finset.mem_filter.mp (hT hL)).1, ?_⟩
        intro r
        obtain ⟨p, hm, hc⟩ := hcolor L hL r
        exact ⟨p, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, hc⟩)
  have hsize := (le_max_right N _).trans hn
  have hscale : (64*d)^2 * K < V.card := by omega
  have hB : 64*d*B.card ≤ V.card := by
    have hsq := Nat.mul_le_mul_left ((64*d)^2) hb
    have hlim := Nat.mul_le_mul_right V.card hscale.le
    have hh : (64*d*B.card)^2 ≤ V.card^2 := by
      calc _ = (64*d)^2 * B.card^2 := by ring
           _ ≤ _ := hsq
           _ = ((64*d)^2 * K) * V.card := by ring
           _ ≤ _ := by simpa [pow_two] using hlim
    nlinarith
  have hbad := Nat.mul_le_mul_left (8*d) hex
  have hlim := Nat.mul_le_mul_right V.card hB
  have hgood := Nat.mul_le_mul_left (8*d) hcount
  have hpart := Finset.card_filter_add_card_filter_not (s := A) good
  have htotal : 4*d*A.card < V.card^2 := by
    have hpart' := congrArg (fun k : ℕ => 8*d*k) hpart
    rw [Nat.mul_add] at hpart'
    nlinarith only [hpart', hgood, hsmall, hbad, hlim]
  by_contra! hall
  have hdense : ∀ p ∈ V, V.card ≤ d * (A.filter (fun L => p ∈ L)).card := hall
  have hsum := Finset.sum_le_sum hdense
  have hinc : (∑ p ∈ V, (A.filter (fun L => p ∈ L)).card) = A.card * 4 := by
    have hswap : (∑ p ∈ V, (A.filter (fun L => p ∈ L)).card) =
        ∑ L ∈ A, (V.filter (fun p => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
    rw [hswap]
    exact (Finset.sum_congr rfl (fun L hL => four_points (hline hL))).trans (by simp)
  rw [← Finset.mul_sum, hinc] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2
