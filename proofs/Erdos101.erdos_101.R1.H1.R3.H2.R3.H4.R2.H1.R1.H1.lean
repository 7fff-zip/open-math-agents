import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1
import Mathlib
namespace OMAProof75463H1
open EuclideanGeometry
open scoped Classical
lemma lsymm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by rw [Set.pair_comm]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H1 := by
  intro S p A hp hA
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun x => x ∈ L)).erase p) := by
    intro L hL M hM hne
    refine Finset.disjoint_left.mpr ?_
    intro x h1 h2
    obtain ⟨hxp, hx1⟩ := Finset.mem_erase.mp h1
    obtain ⟨-, hx2⟩ := Finset.mem_erase.mp h2
    have hL4 := (hA L hL).2
    have hM4 := (hA M hM).2
    apply hne
    rw [← line_eq_of_two hL4 (hA L hL).1 (Finset.mem_filter.mp hx1).2 (Ne.symm hxp),
      ← line_eq_of_two hM4 (hA M hM).1 (Finset.mem_filter.mp hx2).2 (Ne.symm hxp)]
  have hcard : ∀ L ∈ A, ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
    intro L hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, (hA L hL).1⟩), l4_four (hA L hL).2]
  have hsub : A.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p := by
    intro x hx
    obtain ⟨L, -, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxp, hx1⟩ := Finset.mem_erase.mp hxL
    exact Finset.mem_erase.mpr ⟨hxp, (Finset.mem_filter.mp hx1).1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hp] at h1
  rw [mul_comm]
  exact h1

end OMAProof75463H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H1 := OMAProof75463H1.main
