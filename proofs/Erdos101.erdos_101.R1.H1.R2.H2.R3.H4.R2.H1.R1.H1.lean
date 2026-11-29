import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H1.R1.H1: the cherry identity. Every line L of B carries
-- exactly one point of W1, call it psi L. For x in W0, psi is injective on the lines of B through x,
-- since two of them with the same point of W1 would share two distinct points (W0 and W1 are
-- disjoint), and its image is the set N x of points of W1 joined to x by a line of B. So
-- deg x ^ 2 = deg x + |N x offDiag|, and the pairs of W1 offDiag whose common shadow contains x are
-- exactly N x offDiag. Summing over x, the first terms add up to |B| because every line of B has
-- exactly one point of W0, and exchanging the order of summation turns the second into the sum of
-- the common shadows.

namespace OMAStepE101Cherry

open Finset EuclideanGeometry
open scoped Classical

theorem line_eq_of_mem {a b p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) : line[ℝ, a, b] = line[ℝ, p, q] := by
  have hcol : Collinear ℝ ({p, q, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  apply le_antisymm
  · apply affineSpan_pair_le_of_mem_of_mem
    · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
  · exact affineSpan_pair_le_of_mem_of_mem hp hq

/-- Two lines of a finite set through two distinct points coincide. -/
theorem lines_eq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    {L L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hL' : L' ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {p x : EuclideanSpace ℝ (Fin 2)} (hpx : p ≠ x) (hp : p ∈ L) (hx : x ∈ L) (hp' : p ∈ L')
    (hx' : x ∈ L') : L = L' := by
  dsimp only [linesWithPointsFor] at hL hL'
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  obtain ⟨⟨a', _, b', _, _, rfl⟩, _⟩ := hL'
  rw [line_eq_of_mem hpx hp hx, line_eq_of_mem hpx hp' hx']

theorem unique_pt (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (h : (A.filter (fun p => p ∈ L)).card = 1) :
    ∃ p, p ∈ A ∧ p ∈ L ∧ ∀ q ∈ A, q ∈ L → q = p := by
  obtain ⟨p, hp⟩ := card_eq_one.mp h
  have hp' : p ∈ A.filter (fun p => p ∈ L) := by
    rw [hp]
    exact mem_singleton_self p
  refine ⟨p, (mem_filter.mp hp').1, (mem_filter.mp hp').2, fun q hq hqL => ?_⟩
  have hq' : q ∈ A.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hq, hqL⟩
  rw [hp] at hq'
  exact mem_singleton.mp hq'

theorem main (S W0 W1 : Finset (EuclideanSpace ℝ (Fin 2)))
    (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) (hdisj : Disjoint W0 W1)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (W0.filter (fun x => x ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1) :
    B.card + ∑ pq ∈ W1.offDiag,
        (W0.filter (fun x =>
          (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card =
      ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2 := by
  have hex : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), ∃ p : EuclideanSpace ℝ (Fin 2),
      L ∈ B → p ∈ W1 ∧ p ∈ L ∧ ∀ q ∈ W1, q ∈ L → q = p := by
    intro L
    by_cases hL : L ∈ B
    · obtain ⟨p, hp⟩ := unique_pt W1 L (hB L hL).2.2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose ψ hψ using hex
  have hdeg : ∀ x ∈ W0, (B.filter (fun L => x ∈ L)).card =
      (W1.filter (fun p => ∃ L ∈ B, p ∈ L ∧ x ∈ L)).card := by
    intro x hx
    have himage : (B.filter (fun L => x ∈ L)).image ψ =
        W1.filter (fun p => ∃ L ∈ B, p ∈ L ∧ x ∈ L) := by
      ext p
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨L, ⟨hL, hxL⟩, rfl⟩
        obtain ⟨h1, h2, _⟩ := hψ L hL
        exact ⟨h1, L, hL, h2, hxL⟩
      · rintro ⟨hp, L, hL, hpL, hxL⟩
        exact ⟨L, ⟨hL, hxL⟩, ((hψ L hL).2.2 p hp hpL).symm⟩
    have hinj : Set.InjOn ψ (B.filter (fun L => x ∈ L) : Set _) := by
      intro L hL L' hL' hLL'
      have hL1 := mem_filter.mp (mem_coe.mp hL)
      have hL1' := mem_filter.mp (mem_coe.mp hL')
      obtain ⟨_, h2, _⟩ := hψ L hL1.1
      obtain ⟨h1', h2', _⟩ := hψ L' hL1'.1
      have hne : ψ L' ≠ x := fun h => disjoint_left.mp hdisj hx (h ▸ h1')
      exact lines_eq S (hB L hL1.1).1 (hB L' hL1'.1).1 hne (hLL' ▸ h2) hL1.2 h2' hL1'.2
    rw [← himage, card_image_of_injOn hinj]
  have hshadow : ∀ x ∈ W0, W1.offDiag.filter (fun pq =>
      (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L)) =
      (W1.filter (fun p => ∃ L ∈ B, p ∈ L ∧ x ∈ L)).offDiag := by
    intro x _
    ext pq
    simp only [mem_filter, mem_offDiag]
    tauto
  have hsq : ∀ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2 =
      (B.filter (fun L => x ∈ L)).card + (W1.offDiag.filter (fun pq =>
        (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card := by
    intro x hx
    rw [hshadow x hx, offDiag_card, ← hdeg x hx, sq]
    exact (Nat.add_sub_of_le (Nat.le_mul_self _)).symm
  have hsum1 : ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card = B.card := by
    have hswap : ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card =
        ∑ L ∈ B, (W0.filter (fun x => x ∈ L)).card := by
      simp only [card_filter]
      exact sum_comm
    rw [hswap, sum_congr rfl (fun L hL => (hB L hL).2.1), sum_const, smul_eq_mul, mul_one]
  have hsum2 : ∑ x ∈ W0, (W1.offDiag.filter (fun pq =>
      (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card =
      ∑ pq ∈ W1.offDiag, (W0.filter (fun x =>
        (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card := by
    simp only [card_filter]
    exact sum_comm
  rw [sum_congr rfl hsq, sum_add_distrib, hsum1, hsum2]

end OMAStepE101Cherry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H1 := by
  intro S W0 W1 B hdisj hB
  exact OMAStepE101Cherry.main S W0 W1 B hdisj hB
