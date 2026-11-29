import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4

/-!
# Sampling four-point lines for bounded-degree interpolation

The first hypothesis concerns triples on a bounded sample of incident lines.
The second concerns arbitrary four-point blocks and uses only the dimension of
polynomial coefficient space. Subtracting two polynomials with identical
sample evaluations supplies the common zero set needed for the second step.

Credit: @bennybuoy
-/
namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Local interpolation obstruction. In a positive fraction of samples one can
delete a point per line so the remaining evaluations fail to distinguish
polynomials of degree at most d. The sample size depends only on d. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), τ * (W.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      (∀ p ∈ W, τ * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      let k := (d + 1) ^ 2
      α * (A.card : ℝ) ^ k ≤
        ((Finset.univ.filter fun s : Fin k → A =>
          ∃ Q : Fin k → Finset ℝ²,
            (∀ i, Q i ⊆ W.filter (fun p => p ∈ (s i).val) ∧ (Q i).card = 3) ∧
            ¬ Set.InjOn (fun F : MvPolynomial (Fin 2) ℝ =>
              fun p : ↥(Finset.univ.biUnion Q) => eval (fun j => p.val j) F)
                {F | F.totalDegree ≤ d}).card : ℝ)

/-- Fractional Helly for four-point blocks. A block offers four possible
linear subspaces of coefficient space, one per triple. Along a branch
intersecting these subspaces, each strict dimension drop costs at least
one dimension. Samples that survive with a nonzero intersection must
therefore often meet a block without a drop. -/
def H2 : Prop :=
  ∀ (d : ℕ) (α : ℝ), 0 < α → ∃ β : ℝ, 0 < β ∧
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Finset ℝ²),
      (∀ L ∈ A, (P L).card = 4) →
      let k := (d + 1) ^ 2
      α * (A.card : ℝ) ^ k ≤
        ((Finset.univ.filter fun s : Fin k → A =>
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ i, 3 ≤ ((P (s i)).filter (fun p => eval (fun j => p j) F = 0)).card).card : ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        β * A.card ≤ ((A.filter fun L =>
          3 ≤ ((P L).filter (fun p => eval (fun j => p j) F = 0)).card).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.H1 := by
  intro localTest helly τ hτ
  obtain ⟨d, α, hα, N, test⟩ := localTest τ hτ
  obtain ⟨β, hβ, extract⟩ := helly d α hα
  refine ⟨d, β * τ, mul_pos hβ hτ, N, ?_⟩
  intro W hN hcap A hdense hfour hdeg
  let P (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  have hsize : ∀ L ∈ A, (P L).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.four_points_card (hfour L hL)
  obtain ⟨F, hn, hd, hmany⟩ := extract A P hsize (by
    apply (test W hN hcap A hdense hfour hdeg).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro s hs
    obtain ⟨Q, hQ, hbad⟩ := (Finset.mem_filter.mp hs).2
    unfold Set.InjOn at hbad
    push Not at hbad
    obtain ⟨f, hf, g, hg, heval, hne⟩ := hbad
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f - g, sub_ne_zero.mpr hne,
      (totalDegree_sub _ _).trans (max_le hf hg), ?_⟩
    intro i
    rw [← (hQ i).2]
    apply Finset.card_le_card
    intro p hp
    have hpU := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    have he := congrFun heval ⟨p, hpU⟩
    exact Finset.mem_filter.mpr ⟨(hQ i).1 hp, by simpa [map_sub, sub_eq_zero] using he⟩)
  let B := A.filter fun L => 3 ≤ ((P L).filter (fun p => eval (fun j => p j) F = 0)).card
  refine ⟨F, hn, hd, B, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdense hβ.le).trans hmany
  · intro L hL
    simpa [P, Finset.filter_filter] using (Finset.mem_filter.mp hL).2

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R2
