import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1

/-!
Every 4-point line is axis-aligned or has positive or negative slope.
The larger of the three subfamilies keeps a positive share of the lines.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped EuclideanGeometry Classical

private theorem third_ge {ρ n : ℝ} {a b c d : ℕ}
    (hsum : d ≤ a + b + c) (hle : ρ * n ≤ (d : ℝ)) :
    ρ / 3 * n ≤ (a : ℝ) ∨ ρ / 3 * n ≤ (b : ℝ) ∨ ρ / 3 * n ≤ (c : ℝ) := by
  by_contra h
  push_neg at h
  have : (d : ℝ) ≤ (a : ℝ) + (b : ℝ) + (c : ℝ) := by exact_mod_cast hsum
  linarith

private theorem bary_on_line {p q z : ℝ²} (hz : z ∈ line[ℝ, p, q]) :
    ∃ r : ℝ, z = (1 - r) • p + r • q := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

private theorem same_sign {p q x y : ℝ²}
    (hx : x ∈ line[ℝ, p, q]) (hy : y ∈ line[ℝ, p, q]) (hxy : x ≠ y)
    (hbase : 0 < (q 0 - p 0) * (q 1 - p 1)) :
    0 < (x 0 - y 0) * (x 1 - y 1) := by
  obtain ⟨r, hx⟩ := bary_on_line hx
  obtain ⟨s, hy⟩ := bary_on_line hy
  have hrs : r ≠ s := by
    intro h
    apply hxy
    rw [hx, hy, h]
  have hdiff : x - y = (r - s) • (q - p) := by
    rw [hx, hy]
    module
  have h0 : x 0 - y 0 = (r - s) * (q 0 - p 0) := by
    have := congr_arg (fun z : ℝ² => z 0) hdiff
    simpa [PiLp.sub_apply, PiLp.smul_apply] using this
  have h1 : x 1 - y 1 = (r - s) * (q 1 - p 1) := by
    have := congr_arg (fun z : ℝ² => z 1) hdiff
    simpa [PiLp.sub_apply, PiLp.smul_apply] using this
  have : (x 0 - y 0) * (x 1 - y 1) = (r - s) ^ 2 * ((q 0 - p 0) * (q 1 - p 1)) := by
    rw [h0, h1]
    ring
  rw [this]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hrs)) hbase

private theorem same_sign_neg {p q x y : ℝ²}
    (hx : x ∈ line[ℝ, p, q]) (hy : y ∈ line[ℝ, p, q]) (hxy : x ≠ y)
    (hbase : (q 0 - p 0) * (q 1 - p 1) < 0) :
    (x 0 - y 0) * (x 1 - y 1) < 0 := by
  obtain ⟨r, hx⟩ := bary_on_line hx
  obtain ⟨s, hy⟩ := bary_on_line hy
  have hrs : r ≠ s := by
    intro h
    apply hxy
    rw [hx, hy, h]
  have hdiff : x - y = (r - s) • (q - p) := by
    rw [hx, hy]
    module
  have h0 : x 0 - y 0 = (r - s) * (q 0 - p 0) := by
    have := congr_arg (fun z : ℝ² => z 0) hdiff
    simpa [PiLp.sub_apply, PiLp.smul_apply] using this
  have h1 : x 1 - y 1 = (r - s) * (q 1 - p 1) := by
    have := congr_arg (fun z : ℝ² => z 1) hdiff
    simpa [PiLp.sub_apply, PiLp.smul_apply] using this
  have : (x 0 - y 0) * (x 1 - y 1) = (r - s) ^ 2 * ((q 0 - p 0) * (q 1 - p 1)) := by
    rw [h0, h1]
    ring
  rw [this]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hrs)) hbase

private theorem classify {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → 0 < (q 0 - p 0) * (q 1 - p 1)) ∨
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → (q 0 - p 0) * (q 1 - p 1) < 0) ∨
    (∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ (p 0 = q 0 ∨ p 1 = q 1)) := by
  obtain ⟨⟨p, hpW, q, hqW, hpq, rfl⟩, _⟩ := hL
  have hpL : p ∈ line[ℝ, p, q] := left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ line[ℝ, p, q] := right_mem_affineSpan_pair ℝ p q
  by_cases h0 : p 0 = q 0
  · exact Or.inr (Or.inr ⟨p, hpW, q, hqW, hpL, hqL, hpq, Or.inl h0⟩)
  by_cases h1 : p 1 = q 1
  · exact Or.inr (Or.inr ⟨p, hpW, q, hqW, hpL, hqL, hpq, Or.inr h1⟩)
  have hbase : (q 0 - p 0) * (q 1 - p 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (fun h => h0 h.symm)) (sub_ne_zero.mpr (fun h => h1 h.symm))
  rcases lt_or_gt_of_ne hbase with hlt | hgt
  · refine Or.inr (Or.inl ?_)
    intro x hx y hy hxL hyL hxy
    exact same_sign_neg (p := p) (q := q) (x := y) (y := x) hyL hxL hxy.symm hlt
  · refine Or.inl ?_
    intro x hx y hy hxL hyL hxy
    exact same_sign (p := p) (q := q) (x := y) (y := x) hyL hxL hxy.symm hgt

def H1 : Prop :=
  ∀ (C : ℕ) (η : ℝ), 0<η → ∃ μ : ℝ, 0<μ ∧ ∃ N : ℕ,
  ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    η*(W.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
        let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
        (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    (∀ L ∈ A, ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
      0 < (q 0 - p 0) * (q 1 - p 1)) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
      ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
        e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
        (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
        t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
      (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∃ T t g h, ok T t g h ∧
      μ*(W.card : ℝ)^4 ≤ ∑ e∈T, ((R (T.image i) g (i e)).card : ℝ)

def H2 : Prop :=
  ∀ (C : ℕ) (η : ℝ), 0<η → ∃ μ : ℝ, 0<μ ∧ ∃ N : ℕ,
  ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    η*(W.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
        let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
        (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    (∀ L ∈ A, ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
      (q 0 - p 0) * (q 1 - p 1) < 0) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
      ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
        e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
        (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
        t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
      (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∃ T t g h, ok T t g h ∧
      μ*(W.card : ℝ)^4 ≤ ∑ e∈T, ((R (T.image i) g (i e)).card : ℝ)

def H3 : Prop :=
  ∀ (C : ℕ) (η : ℝ), 0<η → ∃ μ : ℝ, 0<μ ∧ ∃ N : ℕ,
  ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    η*(W.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
        let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
        (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    (∀ L ∈ A, ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ (p 0 = q 0 ∨ p 1 = q 1)) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
      ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
        e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
        (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
        t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
      (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∃ T t g h, ok T t g h ∧
      μ*(W.card : ℝ)^4 ≤ ∑ e∈T, ((R (T.image i) g (i e)).card : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1.H1 := by
  intro hPos hNeg hAxis C η hη
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨μ1, hμ1, N1, k1⟩ := hPos C (η / 3) hη3
  obtain ⟨μ2, hμ2, N2, k2⟩ := hNeg C (η / 3) hη3
  obtain ⟨μ3, hμ3, N3, k3⟩ := hAxis C (η / 3) hη3
  refine ⟨min μ1 (min μ2 μ3), lt_min hμ1 (lt_min hμ2 hμ3), max N1 (max N2 N3), ?_⟩
  intro W B A hN h5 hsub hsmall hdense hinc
  let Apos := A.filter (fun L => ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
    0 < (q 0 - p 0) * (q 1 - p 1))
  let Aneg := A.filter (fun L => ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
    (q 0 - p 0) * (q 1 - p 1) < 0)
  let Aaxis := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    (p 0 = q 0 ∨ p 1 = q 1))
  have hcover : A ⊆ (Apos ∪ Aneg) ∪ Aaxis := by
    intro L hL
    rcases classify (hinc L hL).1 with hpos | hneg | haxis
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hL, hpos⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hL, hneg⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hL, haxis⟩)
  have hsum : A.card ≤ Apos.card + Aneg.card + Aaxis.card := by
    refine (card_le_card hcover).trans ?_
    refine (card_union_le _ _).trans ?_
    exact Nat.add_le_add_right (card_union_le _ _) _
  have hthird := third_ge hsum hdense
  rcases hthird with hpos | hneg | haxis
  · obtain ⟨T, t, g, h, hok, hmass⟩ := k1 W B Apos
      ((le_max_left N1 _).trans hN) h5 hsub hsmall hpos
      (fun L hL => hinc L (mem_filter.mp hL).1)
      (fun L hL => (mem_filter.mp hL).2)
    rcases hok with ⟨hdisj, hinj, hmarked⟩
    refine ⟨T, t, g, h, ⟨hdisj, hinj, ?_⟩, ?_⟩
    · intro e he
      rcases hmarked e he with ⟨hne1, hne2, hne3, hLe, haff, hg, hh⟩
      exact ⟨hne1, hne2, hne3, mem_of_subset (filter_subset _ A) hLe, haff, hg, hh⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left μ1 _)
        (pow_nonneg (Nat.cast_nonneg _) 4)).trans hmass
  · obtain ⟨T, t, g, h, hok, hmass⟩ := k2 W B Aneg
      ((le_max_left N2 N3).trans ((le_max_right N1 _).trans hN)) h5 hsub hsmall hneg
      (fun L hL => hinc L (mem_filter.mp hL).1)
      (fun L hL => (mem_filter.mp hL).2)
    rcases hok with ⟨hdisj, hinj, hmarked⟩
    refine ⟨T, t, g, h, ⟨hdisj, hinj, ?_⟩, ?_⟩
    · intro e he
      rcases hmarked e he with ⟨hne1, hne2, hne3, hLe, haff, hg, hh⟩
      exact ⟨hne1, hne2, hne3, mem_of_subset (filter_subset _ A) hLe, haff, hg, hh⟩
    · have hμ : min μ1 (min μ2 μ3) ≤ μ2 := (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hμ (pow_nonneg (Nat.cast_nonneg _) 4)).trans hmass
  · obtain ⟨T, t, g, h, hok, hmass⟩ := k3 W B Aaxis
      ((le_max_right N2 N3).trans ((le_max_right N1 _).trans hN)) h5 hsub hsmall haxis
      (fun L hL => hinc L (mem_filter.mp hL).1)
      (fun L hL => (mem_filter.mp hL).2)
    rcases hok with ⟨hdisj, hinj, hmarked⟩
    refine ⟨T, t, g, h, ⟨hdisj, hinj, ?_⟩, ?_⟩
    · intro e he
      rcases hmarked e he with ⟨hne1, hne2, hne3, hLe, haff, hg, hh⟩
      exact ⟨hne1, hne2, hne3, mem_of_subset (filter_subset _ A) hLe, haff, hg, hh⟩
    · have hμ : min μ1 (min μ2 μ3) ≤ μ3 := (min_le_right _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right hμ (pow_nonneg (Nat.cast_nonneg _) 4)).trans hmass

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1
