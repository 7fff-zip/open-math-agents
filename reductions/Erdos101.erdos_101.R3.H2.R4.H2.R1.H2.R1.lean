import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1

/-! Order the points by a generic projection and localize four-point lines to four
parallel strips. The remaining incidence question concerns doubly blocked secants. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite four_points line_through)

/-- Ordered extraction for a linear four-uniform hypergraph. Partition the vertices
in rank order into T nearly equal blocks. Each edge that repeats a block consumes
a different within-block pair. For T large compared to s these pairs account for
less than half the edges. Some four distinct blocks then retain positive density. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ c N : ℕ, ∀ {α ι : Type} (V : Finset α) (A : Finset ι)
    (E : ι → Finset α) (u : α → ℝ), N ≤ V.card → Set.InjOn u V →
    (∀ l ∈ A, E l ⊆ V ∧ (E l).card = 4) →
    (∀ l ∈ A, ∀ k ∈ A, ∀ p ∈ E l, ∀ q ∈ E l,
      p ≠ q → p ∈ E k → q ∈ E k → l = k) →
    V.card ^ 2 ≤ s * A.card →
    ∃ W : Fin 4 → Finset α, (∀ i, W i ⊆ V) ∧
      (∀ i j, i < j → ∀ p ∈ W i, ∀ q ∈ W j, u p < u q) ∧
      ∃ D ⊆ A, (∀ l ∈ D, ∀ i, ∃ p ∈ W i, p ∈ E l) ∧ V.card ^ 2 ≤ c * D.card

/-- In four parallel, strictly ordered strips, count pairs from the two outer
sets whose joining line meets both inner sets. Only points in the four sets
need anchor witnesses. The parameter n bounds their total size. -/
def H2 : Prop :=
  ∀ K c : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (W : Fin 4 → Finset ℝ²) (B : Finset ℝ²) (t : ℝ),
    let U := Finset.univ.biUnion W
    U.card ≤ n → B.card ^ 2 ≤ K * n → Disjoint U B →
    NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ i j, i < j → ∀ p ∈ W i, ∀ q ∈ W j, p 0 + t * p 1 < q 0 + t * q 1) →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f U → Set.InjOn g U → Disjoint (U.image f) (U.image g) →
      (∀ p ∈ U, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ U.image f ∪ U.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      c * (((W 0) ×ˢ (W 3)).filter (fun pq =>
        (∃ x ∈ W 1, x ∈ line[ℝ, pq.1, pq.2]) ∧
        (∃ y ∈ W 2, y ∈ line[ℝ, pq.1, pq.2]))).card < n ^ 2

lemma separating_projection (V : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) V := by
  let forbidden := (V ×ˢ V).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset forbidden
  refine ⟨t, ?_⟩
  intro p hp q hq he
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases hy : p 1 = q 1
  · have hx : p 0 = q 0 := by rw [hy] at he; linarith
    ext i
    fin_cases i <;> assumption
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    linarith only [he, mul_sub t (p 1) (q 1)]

lemma dense_pencils {V : Finset ℝ²} {d : ℕ}
    (hd : ∀ p ∈ V, V.card ≤ d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) :
    V.card ^ 2 ≤ (4 * d) * (four_lines_finite V).toFinset.card := by
  let A := (four_lines_finite V).toFinset
  have hinc : (∑ p ∈ V, (A.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ A, (V.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  calc V.card ^ 2 = ∑ _p ∈ V, V.card := by simp [pow_two]
       _ ≤ ∑ p ∈ V, d * (A.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hd
       _ = d * (∑ L ∈ A, (V.filter (fun p => p ∈ L)).card) := by rw [← Finset.mul_sum, hinc]
       _ = (4 * d) * A.card := by
         rw [Finset.sum_congr rfl (fun L hL => four_points ((Set.Finite.mem_toFinset _).mp hL))]
         simp [A, Nat.mul_assoc, Nat.mul_comm]

lemma transversal_bound {V : Finset ℝ²} (W : Fin 4 → Finset ℝ²) (t : ℝ)
    (hord : ∀ i j, i < j → ∀ p ∈ W i, ∀ q ∈ W j, p 0 + t * p 1 < q 0 + t * q 1)
    (D : Finset (AffineSubspace ℝ ℝ²))
    (hD : ∀ L ∈ D, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hmeet : ∀ L ∈ D, ∀ i, ∃ p ∈ W i, p ∈ L) :
    D.card ≤ (((W 0) ×ˢ (W 3)).filter (fun pq =>
      (∃ x ∈ W 1, x ∈ line[ℝ, pq.1, pq.2]) ∧
      (∃ y ∈ W 2, y ∈ line[ℝ, pq.1, pq.2]))).card := by
  let pairs := ((W 0) ×ˢ (W 3)).filter (fun pq =>
    (∃ x ∈ W 1, x ∈ line[ℝ, pq.1, pq.2]) ∧ (∃ y ∈ W 2, y ∈ line[ℝ, pq.1, pq.2]))
  have hcover : D ⊆ pairs.image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨p, hp, hpL⟩ := hmeet L hL 0
    obtain ⟨q, hq, hqL⟩ := hmeet L hL 3
    have hpq : p ≠ q := fun he => (ne_of_lt (hord 0 3 (by decide) p hp q hq))
      (congrArg (fun x : ℝ² => x 0 + t * x 1) he)
    have hline := line_through (hD L hL) hpL hqL hpq
    refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩, hline⟩
    change (∃ x ∈ W 1, x ∈ line[ℝ, p, q]) ∧ (∃ y ∈ W 2, y ∈ line[ℝ, p, q])
    rw [hline]
    exact ⟨hmeet L hL 1, hmeet L hL 2⟩
  exact (Finset.card_le_card hcover).trans Finset.card_image_le

set_option maxHeartbeats 300000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1.H2 := by
  intro extract secants K d
  obtain ⟨c, N₁, hblocks⟩ := extract (4 * d)
  obtain ⟨N₂, hsec⟩ := secants K c
  refine ⟨max N₁ N₂, ?_⟩
  intro V B hsize hdis hnc hB f g hf hg hfg hmem hgen
  by_contra! hd
  let A := (four_lines_finite V).toFinset
  let E := fun L : AffineSubspace ℝ ℝ² => V.filter (fun p => p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun _ h => (Set.Finite.mem_toFinset _).mp h
  obtain ⟨t, ht⟩ := separating_projection V
  obtain ⟨W, hW, hord, D, hD, hh, hcount⟩ := hblocks V A E _ ((le_max_left _ _).trans hsize) ht
    (fun L hL => ⟨Finset.filter_subset _ _, four_points (hA L hL)⟩)
    (by
      intro L hL M hM p hp q hq hpq hp' hq'
      exact (line_through (hA L hL) (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2 hpq).symm.trans
        (line_through (hA M hM) (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2 hpq))
    (dense_pencils hd)
  let U := Finset.univ.biUnion W
  have hUV : U ⊆ V := Finset.biUnion_subset.mpr (fun i _ => hW i)
  have hsubf := Finset.image_mono (f := f) hUV
  have hsubg := Finset.image_mono (f := g) hUV
  have hsmall := hsec V.card ((le_max_right _ _).trans hsize) W B t
    (Finset.card_le_card hUV) hB (hdis.mono_left hUV)
    (NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.union_subset_union_left hUV)) hnc)
    hord f g (hf.mono (Finset.coe_subset.mpr hUV)) (hg.mono (Finset.coe_subset.mpr hUV))
    (hfg.mono hsubf hsubg) (fun p hp => hmem p (hUV hp))
    (fun M hM => hgen M (Finset.union_subset_union hsubf hsubg hM))
  have hle := transversal_bound W t hord D (fun L hL => hA L (hD hL)) (by
    intro L hL i
    obtain ⟨p, hp, hpL⟩ := hh L hL i
    exact ⟨p, hp, (Finset.mem_filter.mp hpL).2⟩)
  exact (not_lt_of_ge (hcount.trans (Nat.mul_le_mul_left c hle))) hsmall

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1
