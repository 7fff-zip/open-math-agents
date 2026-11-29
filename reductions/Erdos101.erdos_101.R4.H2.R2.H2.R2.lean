import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2
import Mathlib.Combinatorics.Pigeonhole

/-!
Group four-point lines by the irreducible components containing their four points.
In a dense group, two overlapping triples force all four points onto the same cubic.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4
  (four_lines_finite four_points line_through line_mem_four_of_subset)
open OMA.R_Erdos101_erdos_101_R4_H2_R2 (four_lines_le_three_of_deg_le_three)

/-- Factor a nonconstant curve into a bounded cover of its real locus by irreducible
components. The index set allows repetitions. -/
def H1 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F ≠ 0 → 0 < F.totalDegree →
    F.totalDegree ≤ d → ∃ G : Fin (d + 1) → MvPolynomial (Fin 2) ℝ,
      (∀ i, Irreducible (G i) ∧ (G i).totalDegree ≤ d) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ j, eval (fun i => p i) (G j) = 0

/-- Quadratic-density case of Elekes and Szabó's triple-line rigidity theorem
(Theorem 4.1 in On Triple Lines and Cubic Curves). A linear component can supply
at most four points under the five-point exclusion, hence only linearly many
triple lines. In the remaining cubic union all three nonlinear components coincide. -/
def H2 : Prop :=
  ∀ (d : ℕ) (b : ℝ), 0 < b → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ G : Fin 3 → MvPolynomial (Fin 2) ℝ,
      (∀ i, Irreducible (G i) ∧ (G i).totalDegree ≤ d) →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), b * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, ∃ x : Fin 3 ↪ ℝ², line[ℝ, x 0, x 1] = L ∧
          ∀ i, x i ∈ S ∧ x i ∈ L ∧ eval (fun t => x i t) (G i) = 0) →
        (G 0).totalDegree ≤ 3 ∧ ∀ (i : Fin 3) (p : ℝ²),
          eval (fun t => p t) (G i) = 0 → eval (fun t => p t) (G 0) = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2.H2 := by
  intro hcover htriple d c hc
  let b : ℝ := c / ((d : ℝ) + 1) ^ 4
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨N, rigid⟩ := htriple d b hb
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / b)
  refine ⟨max N (max K 1), ?_⟩
  intro S hsize hnc F hF hfour hd hvan
  by_contra! hdense
  obtain ⟨G, hirr, hroot⟩ := hcover d F hF (by omega) hd
  let color (p : ℝ²) : Fin (d + 1) :=
    if hp : p ∈ S then (hroot p (hvan p hp)).choose else 0
  have hcolor (p : ℝ²) (hp : p ∈ S) : eval (fun i => p i) (G (color p)) = 0 := by
    simpa only [color, dif_pos hp] using (hroot p (hvan p hp)).choose_spec
  let A := (four_lines_finite S).toFinset
  have hA {L} (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (four_lines_finite S).mem_toFinset.mp hL
  let points (L) (hL : L ∈ A) : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)) :=
    (Finset.equivFinOfCardEq (four_points (hA hL))).symm
  let pattern (L) : Fin 4 → Fin (d + 1) :=
    if hL : L ∈ A then fun i => color (points L hL i) else fun _ => 0
  let patterns := (Finset.univ : Finset (Fin 4 → Fin (d + 1)))
  have havg : patterns.card • (b * (S.card : ℝ) ^ 2) ≤ (A.card : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
    have hcancel : ((d : ℝ) + 1) ^ 4 * b = c := by
      dsimp [b]
      field_simp
    simpa [patterns, nsmul_eq_mul, ← mul_assoc, hcancel] using hdense
  obtain ⟨g, _, hg⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A) (t := patterns) (f := pattern) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty havg
  let B := A.filter (fun L => pattern L = g)
  have hB : b * (S.card : ℝ) ^ 2 ≤ B.card := hg
  have hmatch {L} (hL : L ∈ B) (i : Fin 4) :
      eval (fun t => (points L (Finset.mem_filter.mp hL).1 i).val t) (G (g i)) = 0 := by
    obtain ⟨hLA, heq⟩ := Finset.mem_filter.mp hL
    have he : color (points L hLA i) = g i := by
      simpa only [pattern, dif_pos hLA] using congrFun heq i
    rw [← he]
    exact hcolor _ (Finset.mem_filter.mp (points L hLA i).property).1
  have hproj (e : Fin 3 ↪ Fin 4) :=
    rigid S (by omega) hnc (fun i => G (g (e i))) (fun i => hirr _) B hB
      (by
        intro L hL
        have hLA := (Finset.mem_filter.mp hL).1
        let x := (e.trans (points L hLA).toEmbedding).trans (Function.Embedding.subtype _)
        have hx (i : Fin 3) : x i ∈ S ∧ x i ∈ L :=
          Finset.mem_filter.mp (points L hLA (e i)).property
        exact ⟨x, line_through (hA hLA) (hx 0).2 (hx 1).2 (x.injective.ne (by decide)),
          fun i => ⟨(hx i).1, (hx i).2, hmatch hL (e i)⟩⟩)
  let e : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by decide⟩
  let f : Fin 3 ↪ Fin 4 := ⟨![0, 1, 3], by decide⟩
  have hdeg : (G (g 0)).totalDegree ≤ 3 := (hproj e).1
  have transfer (i : Fin 4) (p : ℝ²) :
      eval (fun t => p t) (G (g i)) = 0 → eval (fun t => p t) (G (g 0)) = 0 := by
    fin_cases i
    · exact id
    · exact (hproj e).2 1 p
    · exact (hproj e).2 2 p
    · exact (hproj f).2 2 p
  let T := S.filter (fun p => eval (fun t => p t) (G (g 0)) = 0)
  have hsub : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    have hLA := (Finset.mem_filter.mp hL).1
    apply (four_lines_finite T).mem_toFinset.mpr
    apply line_mem_four_of_subset (Finset.filter_subset _ _) (hA hLA)
    intro p hp
    obtain ⟨i, hi⟩ := (points L hLA).surjective ⟨p, hp⟩
    have he : (points L hLA i).val = p := congrArg Subtype.val hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      transfer i p (he ▸ hmatch hL i)⟩
  have hsmall := four_lines_le_three_of_deg_le_three (hirr (g 0)).1.ne_zero hdeg
    (S := T) (fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hsmall
  have hthree : (B.card : ℝ) ≤ 3 := by exact_mod_cast (Finset.card_le_card hsub).trans hsmall
  have hKS : (K : ℝ) ≤ S.card := by exact_mod_cast (show K ≤ S.card by omega)
  have hpos : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have hsq : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
  have hlt := (div_lt_iff₀ hb).mp hK
  linarith [mul_le_mul_of_nonneg_left (hKS.trans hsq) hb.le]

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2
