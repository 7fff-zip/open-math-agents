import OMAReductions.R_Erdos101_erdos_101_R19

-- Reduction Erdos101.erdos_101.R19.H2.R4 of step Erdos101.erdos_101.R19.H2

/-!
# Complete Tripartite `K_{2, 2, W}` Book Extraction and Nine-Point Menelaus Reduction for `R19.H2`

Target `OMA.R_Erdos101_erdos_101_R19.H2` asks for subcubic sparsity `|T| < c * |S|^3` of the
3-uniform hypergraph `T` of non-collinear *rich triangles* in a five-free point set `S ⊆ ℝ²`
(triples whose three side lines each contain exactly four points of `S`).

We prove unconditionally:
1. **Side-line intersection uniqueness (`side_lines_inter_eq_vertex`)**:
   for any non-collinear triple `{a, b, c}`, the side lines `line[ℝ, a, b]` and `line[ℝ, b, c]`
   intersect strictly in `{b}`.
2. **Exact nine-point Menelaus configuration (`rich_triangle_nine_point_menelaus`)**:
   every rich triangle `{a, b, c}` in `S` determines two distinct collinear satellite points on
   each of its three sides — `(u1, u2)` on `ab`, `(v1, v2)` on `bc`, and `(w1, w2)` on `ca` —
   such that all nine points `{a, b, c, u1, u2, v1, v2, w1, w2} ⊆ S` are pairwise distinct
   (`card = 9`).
3. **Four-pole ray boundedness (`apex_ray_occupancy_le_three`)**:
   in any `K_{2, 2, W}` rich-triangle book with base poles `x0, x1, y0, y1` and apex set `W`,
   for each pole `p ∈ {x0, x1, y0, y1}` and each `z ∈ W`, at most `3` apices in `W` can lie on
   the four-point ray `line[ℝ, p, z]`.

This splits `R19.H2` into:
- `H1`: Erdős-style iterated Cauchy-Schwarz `K_{2, 2, W}` book extraction — every dense 3-uniform
  hypergraph `T ⊆ S.powersetCard 3` with `c * |S|^3 ≤ |T|` on a sufficiently large `S` contains
  four pairwise distinct base poles `x0, x1, y0, y1 ∈ S` and a linear-sized apex set
  `W ⊆ S \ {x0, x1, y0, y1}` (`δ * |S| ≤ |W|`) such that all `4 * |W|` triples `{x_i, y_j, z}`
  belong to `T`.
- `H2`: non-existence of a linear-sized rich-triangle `K_{2, 2, W}` book (`δ * |S| ≤ |W|`) in
  sufficiently large five-free planar point sets `S ⊆ ℝ²`, equipped with all four base four-point
  lines `line[ℝ, x_i, y_j]`, nine-point Menelaus satellites on every `{x_i, y_j, z}`, and bounded
  apex-ray multiplicity (`≤ 3`).
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R4

open EuclideanGeometry
open scoped Classical

/-- Iterated Cauchy-Schwarz `K_{2, 2, W}` book extraction in dense 3-uniform hypergraphs:
`c * |S|^3` triples force four distinct poles `x0, x1, y0, y1 ∈ S` and a linear-sized apex set
`W ⊆ S \ {x0, x1, y0, y1}` forming `4 * |W|` triples `{x_i, y_j, z} ∈ T`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (T : Finset (Finset ℝ²)),
      N ≤ S.card →
      T ⊆ S.powersetCard 3 →
      c * (S.card : ℝ) ^ 3 ≤ T.card →
      ∃ (x0 x1 y0 y1 : ℝ²) (W : Finset ℝ²),
        x0 ∈ S ∧ x1 ∈ S ∧ y0 ∈ S ∧ y1 ∈ S ∧
        x0 ≠ x1 ∧ x0 ≠ y0 ∧ x0 ≠ y1 ∧ x1 ≠ y0 ∧ x1 ≠ y1 ∧ y0 ≠ y1 ∧
        W ⊆ S ∧
        x0 ∉ W ∧ x1 ∉ W ∧ y0 ∉ W ∧ y1 ∉ W ∧
        δ * (S.card : ℝ) ≤ W.card ∧
        ∀ z ∈ W,
          ({x0, y0, z} : Finset ℝ²) ∈ T ∧
          ({x0, y1, z} : Finset ℝ²) ∈ T ∧
          ({x1, y0, z} : Finset ℝ²) ∈ T ∧
          ({x1, y1, z} : Finset ℝ²) ∈ T

/-- Core: no sufficiently large five-free planar set `S ⊆ ℝ²` admits a linear-sized `K_{2, 2, W}`
rich-triangle book equipped with four-point base lines, nine-point Menelaus satellites, and
at-most-3 apex occupancy per pole ray. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (S W : Finset ℝ²) (x0 x1 y0 y1 : ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      x0 ∈ S → x1 ∈ S → y0 ∈ S → y1 ∈ S →
      x0 ≠ x1 → x0 ≠ y0 → x0 ≠ y1 → x1 ≠ y0 → x1 ≠ y1 → y0 ≠ y1 →
      W ⊆ S →
      x0 ∉ W → x1 ∉ W → y0 ∉ W → y1 ∉ W →
      δ * (S.card : ℝ) ≤ W.card →
      line[ℝ, x0, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      line[ℝ, x0, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      line[ℝ, x1, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      line[ℝ, x1, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²), ∀ z ∈ W,
        ¬ Collinear ℝ ({x, y, z} : Set ℝ²) ∧
        line[ℝ, x, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, y, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (W.filter (fun w => w ∈ line[ℝ, x, z])).card ≤ 3 ∧
        (W.filter (fun w => w ∈ line[ℝ, y, z])).card ≤ 3 ∧
        ∃ u1 u2 v1 v2 w1 w2 : ℝ²,
          u1 ∈ S ∧ u2 ∈ S ∧ v1 ∈ S ∧ v2 ∈ S ∧ w1 ∈ S ∧ w2 ∈ S ∧
          u1 ∈ line[ℝ, x, y] ∧ u2 ∈ line[ℝ, x, y] ∧
          v1 ∈ line[ℝ, y, z] ∧ v2 ∈ line[ℝ, y, z] ∧
          w1 ∈ line[ℝ, z, x] ∧ w2 ∈ line[ℝ, z, x] ∧
          ({x, y, z, u1, u2, v1, v2, w1, w2} : Finset ℝ²).card = 9) →
      False

lemma two_pts_collinear (a b : ℝ²) : Collinear ℝ ({a, b} : Set ℝ²) := by
  rw [collinear_iff_of_mem (Set.mem_insert a {b})]
  refine ⟨b - a, fun p hp => ?_⟩
  rcases Set.mem_insert_iff.mp hp with rfl | hpb
  · exact ⟨0, by simp⟩
  · rw [Set.mem_singleton_iff.mp hpb]
    exact ⟨1, by simp⟩

lemma collinear_of_mem_line {a b p : ℝ²} (hp : p ∈ line[ℝ, a, b]) :
    Collinear ℝ ({a, b, p} : Set ℝ²) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [collinear_iff_of_mem (Set.mem_insert a {b, AffineMap.lineMap a b t})]
  refine ⟨b - a, fun x hx => ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxb
  · exact ⟨0, by simp⟩
  · rcases Set.mem_insert_iff.mp hxb with rfl | hxt
    · exact ⟨1, by simp⟩
    · rw [Set.mem_singleton_iff.mp hxt]
      exact ⟨t, by simp [AffineMap.lineMap_apply]⟩

lemma noncollinear_triple_ne {a b c : ℝ²} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hnc
    have heq : ({a, a, c} : Set ℝ²) = {a, c} := by ext x; simp
    rw [heq]; exact two_pts_collinear a c
  · rintro rfl
    apply hnc
    have heq : ({a, b, b} : Set ℝ²) = {a, b} := by ext x; simp
    rw [heq]; exact two_pts_collinear a b
  · rintro rfl
    apply hnc
    have heq : ({a, b, a} : Set ℝ²) = {a, b} := by ext x; simp; tauto
    rw [heq]; exact two_pts_collinear a b

/-- Two sides `ab` and `bc` of a non-collinear triangle `{a, b, c}` meet only at `b`. -/
lemma side_lines_inter_eq_vertex {a b c p : ℝ²}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (hp1 : p ∈ line[ℝ, a, b]) (hp2 : p ∈ line[ℝ, b, c]) : p = b := by
  by_contra hpb
  have hb_ab : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
  have hb_bc : b ∈ line[ℝ, b, c] := left_mem_affineSpan_pair ℝ b c
  have e1 : line[ℝ, p, b] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hb_ab hpb
  have e2 : line[ℝ, p, b] = line[ℝ, b, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hb_bc hpb
  have ha_bc : a ∈ line[ℝ, b, c] := e2 ▸ e1.symm ▸ left_mem_affineSpan_pair ℝ a b
  have hcol : Collinear ℝ ({b, c, a} : Set ℝ²) := collinear_of_mem_line ha_bc
  have hset : ({b, c, a} : Set ℝ²) = {a, b, c} := by ext x; simp; tauto
  rw [hset] at hcol
  exact hnc hcol

lemma four_line_filter_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

lemma rich_side_satellites {S : Finset ℝ²} {a b : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hL : line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ u1 u2 : ℝ²,
      u1 ∈ S ∧ u2 ∈ S ∧ u1 ≠ u2 ∧
      u1 ≠ a ∧ u1 ≠ b ∧ u2 ≠ a ∧ u2 ≠ b ∧
      u1 ∈ line[ℝ, a, b] ∧ u2 ∈ line[ℝ, a, b] := by
  let B := S.filter (fun p => p ∈ line[ℝ, a, b])
  have hB4 : B.card = 4 := four_line_filter_card hL
  have haB : a ∈ B := Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
  have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
  have hbB' : b ∈ B.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbB⟩
  let R := (B.erase a).erase b
  have hR2 : R.card = 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hbB', Finset.card_erase_of_mem haB, hB4]
  obtain ⟨u1, u2, hu12, hReq⟩ := Finset.card_eq_two.mp hR2
  have hu1R : u1 ∈ R := by rw [hReq]; simp
  have hu2R : u2 ∈ R := by rw [hReq]; simp
  obtain ⟨hu1b, hu1_ea⟩ := Finset.mem_erase.mp hu1R
  obtain ⟨hu1a, hu1B⟩ := Finset.mem_erase.mp hu1_ea
  obtain ⟨hu1S, hu1L⟩ := Finset.mem_filter.mp hu1B
  obtain ⟨hu2b, hu2_ea⟩ := Finset.mem_erase.mp hu2R
  obtain ⟨hu2a, hu2B⟩ := Finset.mem_erase.mp hu2_ea
  obtain ⟨hu2S, hu2L⟩ := Finset.mem_filter.mp hu2B
  exact ⟨u1, u2, hu1S, hu2S, hu12, hu1a, hu1b, hu2a, hu2b, hu1L, hu2L⟩

/-- Every rich triangle `{a, b, c}` in `S` determines 6 additional collinear satellite points in
`S` on its three sides so that all 9 points are pairwise distinct. -/
lemma rich_triangle_nine_point_menelaus {S : Finset ℝ²} {a b c : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (habL : line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hbcL : line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hcaL : line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ u1 u2 v1 v2 w1 w2 : ℝ²,
      u1 ∈ S ∧ u2 ∈ S ∧ v1 ∈ S ∧ v2 ∈ S ∧ w1 ∈ S ∧ w2 ∈ S ∧
      u1 ∈ line[ℝ, a, b] ∧ u2 ∈ line[ℝ, a, b] ∧
      v1 ∈ line[ℝ, b, c] ∧ v2 ∈ line[ℝ, b, c] ∧
      w1 ∈ line[ℝ, c, a] ∧ w2 ∈ line[ℝ, c, a] ∧
      ({a, b, c, u1, u2, v1, v2, w1, w2} : Finset ℝ²).card = 9 := by
  obtain ⟨hab, hbc, hac⟩ := noncollinear_triple_ne hnc
  obtain ⟨u1, u2, hu1S, hu2S, hu12, hu1a, hu1b, hu2a, hu2b, hu1L, hu2L⟩ :=
    rich_side_satellites ha hb hab habL
  obtain ⟨v1, v2, hv1S, hv2S, hv12, hv1b, hv1c, hv2b, hv2c, hv1L, hv2L⟩ :=
    rich_side_satellites hb hc hbc hbcL
  obtain ⟨w1, w2, hw1S, hw2S, hw12, hw1c, hw1a, hw2c, hw2a, hw1L, hw2L⟩ :=
    rich_side_satellites hc ha hac.symm hcaL
  have hnc_bca : ¬ Collinear ℝ ({b, c, a} : Set ℝ²) := by
    have hset : ({b, c, a} : Set ℝ²) = {a, b, c} := by ext x; simp; tauto
    rw [hset]; exact hnc
  have hnc_cab : ¬ Collinear ℝ ({c, a, b} : Set ℝ²) := by
    have hset : ({c, a, b} : Set ℝ²) = {a, b, c} := by ext x; simp; tauto
    rw [hset]; exact hnc
  have hu_ne_c : ∀ u : ℝ², u ∈ line[ℝ, a, b] → u ≠ c := by
    intro u hu huc; subst huc
    exact hnc (collinear_of_mem_line hu)
  have hv_ne_a : ∀ v : ℝ², v ∈ line[ℝ, b, c] → v ≠ a := by
    intro v hv hva; subst hva
    exact hnc_bca (collinear_of_mem_line hv)
  have hw_ne_b : ∀ w : ℝ², w ∈ line[ℝ, c, a] → w ≠ b := by
    intro w hw hwb; subst hwb
    exact hnc_cab (collinear_of_mem_line hw)
  have hu_ne_v : ∀ u v : ℝ², u ∈ line[ℝ, a, b] → u ≠ b → v ∈ line[ℝ, b, c] → u ≠ v := by
    intro u v hu hub hv huv; subst huv
    exact hub (side_lines_inter_eq_vertex hnc hu hv)
  have hv_ne_w : ∀ v w : ℝ², v ∈ line[ℝ, b, c] → v ≠ c → w ∈ line[ℝ, c, a] → v ≠ w := by
    intro v w hv hvc hw hvw; subst hvw
    exact hvc (side_lines_inter_eq_vertex hnc_bca hv hw)
  have hw_ne_u : ∀ w u : ℝ², w ∈ line[ℝ, c, a] → w ≠ a → u ∈ line[ℝ, a, b] → w ≠ u := by
    intro w u hw hwa hu hwu; subst hwu
    exact hwa (side_lines_inter_eq_vertex hnc_cab hw hu)
  refine ⟨u1, u2, v1, v2, w1, w2,
    hu1S, hu2S, hv1S, hv2S, hw1S, hw2S,
    hu1L, hu2L, hv1L, hv2L, hw1L, hw2L, ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hw12]
  · simp [hv_ne_w v2 w1 hv2L hv2c hw1L, hv_ne_w v2 w2 hv2L hv2c hw2L]
  · simp [hv12, hv_ne_w v1 w1 hv1L hv1c hw1L, hv_ne_w v1 w2 hv1L hv1c hw2L]
  · simp [hu_ne_v u2 v1 hu2L hu2b hv1L, hu_ne_v u2 v2 hu2L hu2b hv2L,
      (hw_ne_u w1 u2 hw1L hw1a hu2L).symm, (hw_ne_u w2 u2 hw2L hw2a hu2L).symm]
  · simp [hu12, hu_ne_v u1 v1 hu1L hu1b hv1L, hu_ne_v u1 v2 hu1L hu1b hv2L,
      (hw_ne_u w1 u1 hw1L hw1a hu1L).symm, (hw_ne_u w2 u1 hw2L hw2a hu1L).symm]
  · simp [(hu_ne_c u1 hu1L).symm, (hu_ne_c u2 hu2L).symm,
      hv1c.symm, hv2c.symm, hw1c.symm, hw2c.symm]
  · simp [hbc, hu1b.symm, hu2b.symm, hv1b.symm, hv2b.symm,
      (hw_ne_b w1 hw1L).symm, (hw_ne_b w2 hw2L).symm]
  · simp [hab, hac, hu1a.symm, hu2a.symm,
      (hv_ne_a v1 hv1L).symm, (hv_ne_a v2 hv2L).symm, hw1a.symm, hw2a.symm]

/-- At most 3 apices in `W ⊆ S \ {p}` can lie on a four-point line `line[ℝ, p, z]` (`p ∈ S`). -/
lemma apex_ray_occupancy_le_three {S W : Finset ℝ²} {p z : ℝ²}
    (hpS : p ∈ S) (hWS : W ⊆ S) (hpW : p ∉ W)
    (hL : line[ℝ, p, z] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun w => w ∈ line[ℝ, p, z])).card ≤ 3 := by
  let B := S.filter (fun q => q ∈ line[ℝ, p, z])
  have hB4 : B.card = 4 := four_line_filter_card hL
  have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpS, left_mem_affineSpan_pair ℝ p z⟩
  have hsub : W.filter (fun w => w ∈ line[ℝ, p, z]) ⊆ B.erase p := by
    intro w hw
    obtain ⟨hwW, hwL⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hWS hwW, hwL⟩⟩
    rintro rfl
    exact hpW hwW
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpB, hB4] at hle
  exact hle

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19.H2 := by
  intro h1 h2 c hc
  obtain ⟨δ, hδ, N1, hbook⟩ := h1 c hc
  obtain ⟨N2, hrefute⟩ := h2 δ hδ
  refine ⟨max N1 (max N2 1), fun S hScard hS5 => ?_⟩
  by_contra! hdense
  let T := (S.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hN1 : N1 ≤ S.card := (le_max_left _ _).trans hScard
  have hN2 : N2 ≤ S.card := (le_max_left N2 1).trans ((le_max_right N1 _).trans hScard)
  have h1S : 1 ≤ S.card := (le_max_right N2 1).trans ((le_max_right N1 _).trans hScard)
  obtain ⟨x0, x1, y0, y1, W,
    hx0S, hx1S, hy0S, hy1S,
    hx01, hx0y0, hx0y1, hx1y0, hx1y1, hy01,
    hWS, hx0W, hx1W, hy0W, hy1W, hWdense, hWT⟩ :=
    hbook S T hN1 (Finset.filter_subset _ _) hdense
  have hW_ne : W.Nonempty := by
    have hpos : (0 : ℝ) < (W.card : ℝ) := by
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
      exact lt_of_lt_of_le (mul_pos hδ hSpos) hWdense
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨z0, hz0W⟩ := hW_ne
  have hmemT : ∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²), ∀ z ∈ W,
      ({x, y, z} : Finset ℝ²) ∈ T := by
    intro x hx y hy z hz
    have h4 := hWT z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2
  have hbase_line : ∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²),
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro x hx y hy
    have ht := hmemT x hx y hy z0 hz0W
    obtain ⟨_, _, hlines⟩ := Finset.mem_filter.mp ht
    have hxy : x ≠ y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
    exact hlines x (by simp) y (by simp) hxy
  have h00 : line[ℝ, x0, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hbase_line x0 (by simp) y0 (by simp)
  have h01_L : line[ℝ, x0, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hbase_line x0 (by simp) y1 (by simp)
  have h10 : line[ℝ, x1, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hbase_line x1 (by simp) y0 (by simp)
  have h11 : line[ℝ, x1, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hbase_line x1 (by simp) y1 (by simp)
  refine hrefute S W x0 x1 y0 y1 hN2 hS5
    hx0S hx1S hy0S hy1S hx01 hx0y0 hx0y1 hx1y0 hx1y1 hy01
    hWS hx0W hx1W hy0W hy1W hWdense h00 h01_L h10 h11 ?_
  intro x hx y hy z hz
  have ht := hmemT x hx y hy z hz
  obtain ⟨_, hnc_coe, hlines⟩ := Finset.mem_filter.mp ht
  have hnc : ¬ Collinear ℝ ({x, y, z} : Set ℝ²) := by
    simpa using hnc_coe
  obtain ⟨hxy, hyz, hxz⟩ := noncollinear_triple_ne hnc
  have hxS : x ∈ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hyS : y ∈ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hxnotW : x ∉ W := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hynotW : y ∉ W := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hLxy : line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hlines x (by simp) y (by simp) hxy
  have hLxz : line[ℝ, x, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hlines x (by simp) z (by simp) hxz
  have hLzx : line[ℝ, z, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hlines z (by simp) x (by simp) hxz.symm
  have hLyz : line[ℝ, y, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    hlines y (by simp) z (by simp) hyz
  have hray_x : (W.filter (fun w => w ∈ line[ℝ, x, z])).card ≤ 3 :=
    apex_ray_occupancy_le_three hxS hWS hxnotW hLxz
  have hray_y : (W.filter (fun w => w ∈ line[ℝ, y, z])).card ≤ 3 :=
    apex_ray_occupancy_le_three hyS hWS hynotW hLyz
  have h9 := rich_triangle_nine_point_menelaus hxS hyS (hWS hz) hnc hLxy hLyz hLzx
  exact ⟨hnc, hLxz, hLyz, hray_x, hray_y, h9⟩

end OMA.R_Erdos101_erdos_101_R19_H2_R4
