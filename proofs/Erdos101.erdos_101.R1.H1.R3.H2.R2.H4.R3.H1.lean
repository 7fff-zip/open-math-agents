import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h1.symm]
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 1 = p 1} := by
  have h0 : p 0 ≠ q 0 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h1]
  · intro hz
    change z 1 = p 1 at hz
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h0.symm]
        ring
      · simp [h1, hz]
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma axis_line_eq (k : Fin 2) {p q : ℝ²} (hpq : p ≠ q) (hk : p k = q k) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z k = p k} := by
  fin_cases k
  · exact vertical_line_eq hpq hk
  · exact horizontal_line_eq hpq hk

private lemma axis_count (k : Fin 2) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p k = q k)).card ≤ S.card := by
  let V := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p k = q k)
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hfour : ∀ L ∈ A, (pts L).card = 4 := fun L hL => by
    simpa [pts, ← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using (hA L hL).2
  have hfiber : ∀ L ∈ V, ∃ x : ℝ, (L : Set ℝ²) = {z : ℝ² | z k = x} := by
    intro L hL
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, hpk⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hLA
    exact ⟨p k, (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq) ▸ axis_line_eq k hpq hpk⟩
  have hdisj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨x, hx⟩ := hfiber L hL
    obtain ⟨y, hy⟩ := hfiber M hM
    have hzx : z k = x := by
      have : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
      rwa [hx] at this
    have hzy : z k = y := by
      have : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
      rwa [hy] at this
    exact hne (SetLike.coe_injective (hx.trans ((hzx.symm.trans hzy) ▸ hy.symm)))
  calc
    4 * V.card = ∑ _L ∈ V, 4 := by simp [Nat.mul_comm]
    _ = ∑ L ∈ V, (pts L).card := Finset.sum_congr rfl fun L hL =>
          (hfour L (Finset.mem_filter.mp hL).1).symm
    _ = (V.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card fun z hz => by
          obtain ⟨L, _, hzL⟩ := Finset.mem_biUnion.mp hz
          exact (Finset.mem_filter.mp hzL).1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3.H1 := by
  intro S A0 hA0
  let Av := A0.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A0.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := A0.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : A0 ⊆ Av ∪ Ah ∪ A' := by
    intro L hL
    by_cases h0 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h0⟩))
    · by_cases h1 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h1⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
        intro p hp q hq hpL hqL hpq
        exact ⟨fun e0 => h0 ⟨p, hp, q, hq, hpL, hqL, hpq, e0⟩,
          fun e1 => h1 ⟨p, hp, q, hq, hpL, hqL, hpq, e1⟩⟩
  have hcard : A0.card ≤ Av.card + Ah.card + A'.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le (Av ∪ Ah) A').trans (Nat.add_le_add_right (Finset.card_union_le Av Ah) _))
  have hv : 4 * Av.card ≤ S.card := axis_count 0 S A0 hA0
  have hh : 4 * Ah.card ≤ S.card := axis_count 1 S A0 hA0
  refine ⟨A', Finset.filter_subset _ A0, by omega, fun L hL => (Finset.mem_filter.mp hL).2⟩
