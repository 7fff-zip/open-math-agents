import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
Dense pencils yield quadratically many four-point lines by incidence counting.
An ordered strip packing places edge-disjoint triangles in a tripartite graph.
Triangle removal then gives cubically many triangles, of which at most four
times the square of the point count can be collinear.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2

open EuclideanGeometry SimpleGraph SimpleGraph.TripartiteFromTriangles
open OMA.R_Erdos101_erdos_101_R5
open scoped Classical

/-- Extract four ordered vertical strips and an edge-disjoint triangle for each
retained line. To obtain the strips, divide the sorted abscissas into small
blocks. Every repeated block on a line charges a different within-block pair.
Pigeonhole the remaining lines by their four blocks, then merge intervening
blocks to get a monotone four-colouring. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    ∃ χ : ℝ → Fin 4, Monotone χ ∧ ∃ T : Finset (U × U × U),
      κ * (U.card : ℝ) ^ 2 ≤ T.card ∧ ExplicitDisjoint T ∧
      ∀ a b c : U, (a, b, c) ∈ T →
        χ (a.val 0) = 0 ∧ χ (b.val 0) = 1 ∧ χ (c.val 0) = 2 ∧
        ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²),
          a.val ∈ L ∧ b.val ∈ L ∧ c.val ∈ L ∧
          ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L

/-- Count noncollinear ordered triangles. Their vertices occupy the first three
strips, and each of the three side lines contains a point in every strip.
Thus their union contains nine distinct points with prescribed strip positions. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ U : Finset ℝ²,
    N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
    ∀ χ : ℝ → Fin 4, Monotone χ → ∀ S : Finset (U × U × U),
    (∀ a b c : U, (a, b, c) ∈ S →
      ¬ Collinear ℝ ({a.val, b.val, c.val} : Set ℝ²) ∧
      χ (a.val 0) = 0 ∧ χ (b.val 0) = 1 ∧ χ (c.val 0) = 2 ∧
      ∀ L ∈ ({line[ℝ, a.val, b.val], line[ℝ, a.val, c.val],
        line[ℝ, b.val, c.val]} : Finset (AffineSubspace ℝ ℝ²)),
        ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L) →
    (S.card : ℝ) < ε * (U.card : ℝ) ^ 3

lemma dense_lines {U W : Finset ℝ²} {c : ℝ} (hc : 0 < c) (hWU : W ⊆ U)
    (hw : c * (U.card : ℝ) ≤ W.card)
    (hdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      c * (U.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    c ^ 2 / 4 * (U.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
  let F := (four_lines_finite U).toFinset
  have hF : ∀ L, L ∈ F ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun _ => Set.Finite.mem_toFinset _
  have hpencil (p) (hp : p ∈ W) : c * (U.card : ℝ) ≤ (F.filter (fun L => p ∈ L)).card := by
    obtain ⟨A, ha, hA⟩ := hdeg p hp
    exact ha.trans (Nat.cast_le.mpr (Finset.card_le_card fun L hL =>
      Finset.mem_filter.mpr ⟨(hF L).mpr (hA L hL).2, (hA L hL).1⟩))
  have hcount : (∑ p ∈ W, (F.filter (fun L => p ∈ L)).card) ≤ F.card * 4 := calc
    _ = ∑ L ∈ F, (W.filter (fun p => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
    _ ≤ ∑ L ∈ F, (U.filter (fun p => p ∈ L)).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset_filter _ hWU)
    _ = _ := by simp [Finset.sum_congr rfl (fun L hL => four_points ((hF L).mp hL))]
  have hsum := Finset.sum_le_sum hpencil
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hb : (∑ p ∈ W, ((F.filter (fun L => p ∈ L)).card : ℝ)) ≤ (F.card : ℝ) * 4 := by
    exact_mod_cast hcount
  have hprod := mul_le_mul_of_nonneg_right hw (show 0 ≤ c * (U.card : ℝ) by positivity)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite U)]
  change _ ≤ (F.card : ℝ)
  nlinarith [hsum.trans hb]

lemma collinear_count {U : Finset ℝ²} (D : Finset (U × U × U))
    (hD : ∀ a b c : U, (a, b, c) ∈ D →
      a.val ≠ b.val ∧ Collinear ℝ ({a.val, b.val, c.val} : Set ℝ²) ∧
      line[ℝ, a.val, b.val] ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    D.card ≤ 4 * U.card ^ 2 := by
  let pair := fun t : U × U × U => (t.1, t.2.1)
  have h := Finset.card_le_mul_card_image_of_maps_to (s := D) (t := Finset.univ)
    (f := pair) (fun _ _ => Finset.mem_univ _) 4
  suffices hf : ∀ q ∈ (Finset.univ : Finset (U × U)),
      (D.filter (fun t => pair t = q)).card ≤ 4 by
    simpa [Fintype.card_prod, pow_two] using h hf
  rintro ⟨a, b⟩ _
  let E := D.filter (fun t => pair t = (a, b))
  change E.card ≤ 4
  by_cases he : E.Nonempty
  · obtain ⟨⟨x, y, z⟩, hz⟩ := he
    obtain ⟨hd, hxy⟩ := Finset.mem_filter.mp hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    rw [← four_points (hD x y z hd).2.2]
    apply Finset.card_le_card_of_injOn (fun t : U × U × U => t.2.2.val)
    · rintro ⟨p, q, r⟩ ht
      obtain ⟨hr, hpq⟩ := Finset.mem_filter.mp ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
      obtain ⟨hne, hcol, _⟩ := hD p q r hr
      exact Finset.mem_filter.mpr ⟨r.property,
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne⟩
    · rintro ⟨p, q, r⟩ ht ⟨p', q', r'⟩ ht' heq
      have hpair := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact congrArg (fun s => (p, q, s)) (Subtype.ext heq)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1.H2 := by
  intro hpack hsparse c hc
  obtain ⟨κ, hκ, N₁, hN₁⟩ := hpack (c ^ 2 / 4) (by positivity)
  let η := triangleRemovalBound (κ / 9)
  have hη : 0 < η := triangleRemovalBound_pos (by positivity)
  obtain ⟨N₂, hN₂⟩ := hsparse η hη
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / η)
  refine ⟨max (max N₁ N₂) M, ?_⟩
  intro U W hn hWU hnc _ _ _ _ _ _ _ hdeg
  by_contra! hw
  obtain ⟨χ, hχ, T, hT, hdis, hrole⟩ :=
    hN₁ U (by omega) hnc (dense_lines hc hWU hw hdeg)
  let _ : ExplicitDisjoint T := hdis
  have hfar : (graph T).FarFromTriangleFree (κ / 9) := by
    apply farFromTriangleFree
    push_cast
    simpa [Fintype.card_coe, add_sq] using (show
      κ / 9 * ((U.card : ℝ) + U.card + U.card) ^ 2 ≤ T.card by linarith only [hT])
  let S := (Finset.univ : Finset (U × U × U)).filter fun t =>
    (∃ z, (t.1, t.2.1, z) ∈ T) ∧ (∃ y, (t.1, y, t.2.2) ∈ T) ∧ (∃ x, (x, t.2.1, t.2.2) ∈ T)
  have hcl : (graph T).cliqueFinset 3 ⊆ S.map toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, d, he, hab, had, hbd⟩ := graph_triple hxy hxz hyz
    refine Finset.mem_map.mpr ⟨(a, b, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Graph.in₀₁_iff.mp hab, Graph.in₀₂_iff.mp had, Graph.in₁₂_iff.mp hbd⟩, ?_⟩
    ext v
    simpa only [toTriangle_apply, Finset.mem_insert, Finset.mem_singleton] using
      (Finset.ext_iff.mp he v)
  have hlower : η * (3 * (U.card : ℝ)) ^ 3 ≤ S.card := by
    have hle := hfar.le_card_cliqueFinset
    have hcard : ((graph T).cliqueFinset 3).card ≤ S.card := by
      simpa using Finset.card_le_card hcl
    calc
      _ = triangleRemovalBound (κ / 9) * (Fintype.card (U ⊕ U ⊕ U) : ℝ) ^ 3 := by
        have hsize : (Fintype.card (U ⊕ U ⊕ U) : ℝ) = 3 * U.card := by
          simp only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add]
          ring
        rw [hsize]
      _ ≤ ((graph T).cliqueFinset 3).card := hle
      _ ≤ _ := Nat.cast_le.mpr hcard
  let flat := fun t : U × U × U => Collinear ℝ ({t.1.val, t.2.1.val, t.2.2.val} : Set ℝ²)
  have hsides (a b d : U) (hs : (a, b, d) ∈ S) :
      χ (a.val 0) = 0 ∧ χ (b.val 0) = 1 ∧ χ (d.val 0) = 2 ∧
      ∀ L ∈ ({line[ℝ, a.val, b.val], line[ℝ, a.val, d.val], line[ℝ, b.val, d.val]} :
          Finset (AffineSubspace ℝ ℝ²)), L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L := by
    obtain ⟨⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨ha, hb, _, L, hL, haL, hbL, _, fullL⟩ := hrole a b z hz
    obtain ⟨_, _, hd, M, hM', haM, _, hdM, fullM⟩ := hrole a y d hy
    obtain ⟨_, _, _, K, hK, _, hbK, hdK, fullK⟩ := hrole x b d hx
    have ne_of_color {p q : ℝ²} (h : χ (p 0) ≠ χ (q 0)) : p ≠ q := fun e => h (e ▸ rfl)
    have eL := line_through hL haL hbL (ne_of_color (by rw [ha, hb]; decide))
    have eM := line_through hM' haM hdM (ne_of_color (by rw [ha, hd]; decide))
    have eK := line_through hK hbK hdK (ne_of_color (by rw [hb, hd]; decide))
    refine ⟨ha, hb, hd, ?_⟩
    intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton, eL, eM, eK] at hJ
    rcases hJ with rfl | rfl | rfl
    · exact ⟨hL, fullL⟩
    · exact ⟨hM', fullM⟩
    · exact ⟨hK, fullK⟩
  have hflat := collinear_count (S.filter flat) (by
    intro a b d ht
    obtain ⟨hs, hcol⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha, hb, _, h⟩ := hsides _ _ _ hs
    refine ⟨?_, hcol, (h _ (by simp)).1⟩
    intro e
    rw [e, hb] at ha
    exact (by decide : (1 : Fin 4) ≠ 0) ha)
  have htri := hN₂ U (by omega) hnc χ hχ (S.filter (fun t => ¬ flat t)) (by
    intro a b d ht
    obtain ⟨hs, hnc'⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha, hb, hd, h⟩ := hsides _ _ _ hs
    exact ⟨hnc', ha, hb, hd, fun L hL => (h L hL).2⟩)
  have hsplit := S.card_filter_add_card_filter_not flat
  have hlarge : 4 < η * (U.card : ℝ) := by
    have hu : (M : ℝ) ≤ U.card := Nat.cast_le.mpr (by omega)
    linarith [(div_lt_iff₀ hη).mp (hM.trans_le hu)]
  have herr := mul_le_mul_of_nonneg_right hlarge.le (sq_nonneg (U.card : ℝ))
  have hflat' : ((S.filter flat).card : ℝ) ≤ 4 * (U.card : ℝ) ^ 2 := by exact_mod_cast hflat
  have hsplit' : ((S.filter flat).card : ℝ) + (S.filter (fun t => ¬ flat t)).card = S.card := by
    exact_mod_cast hsplit
  nlinarith [mul_nonneg hη.le (pow_nonneg (Nat.cast_nonneg U.card : (0 : ℝ) ≤ _) 3)]

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2
