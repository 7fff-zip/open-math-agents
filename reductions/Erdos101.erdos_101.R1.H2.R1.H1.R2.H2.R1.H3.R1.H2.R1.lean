import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1

/-!
# Bounding incidences by ordered collinear triples

Group the endpoint pairs by their shared point. The sum of the squared pair counts
is at most the largest pair count times their sum.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Any incidence witnessed by two pairs at the same point is counted by the sum of the
squared pair counts at the witness points. -/
private lemma count_by_witness {α : Type*} (S : Finset α) (G : Finset (α × α))
    (hG : G ⊆ S ×ˢ S) (rel : α → α → α → Prop) (q : (α × α) → (α × α) → Prop)
    [∀ u v, Decidable (q u v)] [∀ z a b, Decidable (rel z a b)]
    (witness : ∀ u v, q u v → ∃ z ∈ S, rel z u.1 v.1 ∧ rel z u.2 v.2) :
    (∑ v ∈ G, ((S ×ˢ S).filter (fun u => q u v)).card) ≤
      ∑ z ∈ S, ((S ×ˢ S).filter (fun p => rel z p.1 p.2)).card ^ 2 := by
  calc
    _ ≤ ∑ v ∈ G, ∑ z ∈ S,
        ((S ×ˢ S).filter (fun u => rel z u.1 v.1 ∧ rel z u.2 v.2)).card := by
      apply Finset.sum_le_sum
      intro v _
      have hsub : (S ×ˢ S).filter (fun u => q u v) ⊆
          S.biUnion (fun z => (S ×ˢ S).filter (fun u => rel z u.1 v.1 ∧ rel z u.2 v.2)) := by
        intro u hu
        obtain ⟨huS, huq⟩ := Finset.mem_filter.mp hu
        obtain ⟨z, hz, h₁, h₂⟩ := witness u v huq
        exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨huS, h₁, h₂⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ z ∈ S, ∑ v ∈ G,
        ((S ×ˢ S).filter (fun u => rel z u.1 v.1 ∧ rel z u.2 v.2)).card := Finset.sum_comm
    _ ≤ ∑ z ∈ S, ∑ v ∈ S ×ˢ S,
        ((S ×ˢ S).filter (fun u => rel z u.1 v.1 ∧ rel z u.2 v.2)).card := by
      apply Finset.sum_le_sum
      intro z _
      exact Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      have fibers : (∑ b ∈ S, (S.filter (fun a => rel z a b)).card) =
          ((S ×ˢ S).filter (fun p => rel z p.1 p.2)).card := by
        calc
          _ = ∑ b ∈ S, ∑ a ∈ S, if rel z a b then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          _ = _ := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      rw [Finset.sum_product]
      let c : α → ℕ := fun b => (S.filter (fun a => rel z a b)).card
      calc
        _ = ∑ a ∈ S, ∑ b ∈ S, c a * c b := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.filter_product (fun x => rel z x a) (fun x => rel z x b), Finset.card_product]
        _ = (∑ a ∈ S, c a) * (∑ b ∈ S, c b) := (Finset.sum_mul_sum S S c c).symm
        _ = _ := by
          dsimp only [c]
          rw [fibers, pow_two]

/-- Subquadratic growth for the number of ordered collinear triples on the smooth real locus.
This is the collinear-triples bound of Elekes and Szabó. -/
def H1 : Prop :=
  let C : ℝ² → ℝ² → ℝ² → Prop := fun z a b =>
    a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b]
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, eval (fun i => p i) (pderiv 1 F) ≠ 0) →
        ((∑ z ∈ S, ((S ×ˢ S).filter (fun p => C z p.1 p.2)).card : ℕ) : ℝ) ≤
          ε * (n : ℝ) ^ 2

/-- For fixed distinct points z and a, at most two points of the set can complete the triple
on their line. Summing over a gives a linear bound on the number of pairs pinned at z. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ z ∈ S,
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ z ≠ p.1 ∧ z ≠ p.2 ∧
      z ∈ line[ℝ, p.1, p.2])).card ≤ 2 * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro hsparse hpinned d _ η hη
  obtain ⟨N, hN⟩ := hsparse d (η / 2) (half_pos hη)
  refine ⟨N, ?_⟩
  intro n hn S hS hcap _ F hF hdeg hd hvan hsmooth Good hGood _
  let C : ℝ² → ℝ² → ℝ² → Prop := fun z a b =>
    a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b]
  let Q : (ℝ² × ℝ²) → (ℝ² × ℝ²) → Prop := fun u v =>
    ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  let k : ℝ² → ℕ := fun z => ((S ×ˢ S).filter (fun p => C z p.1 p.2)).card
  have hK : ∀ z ∈ S, k z ≤ 2 * n := fun z hz =>
    (hpinned S hcap z hz).trans (Nat.mul_le_mul_left 2 hS)
  have hSum : ((∑ z ∈ S, k z : ℕ) : ℝ) ≤ η / 2 * (n : ℝ) ^ 2 :=
    hN n hn S hS hcap F hF hdeg hd hvan hsmooth
  have hEdges : (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q u v)).card) ≤
      ∑ z ∈ S, k z ^ 2 := by
    dsimp only [k]
    refine @count_by_witness _ S Good hGood C Q
      (fun _ _ => inferInstance) (fun _ _ _ => inferInstance) ?_
    rintro u v ⟨z, hz, h₁, h₂, h₃, h₄, h₅, h₆, _, hl₁, hl₂⟩
    exact ⟨z, hz, ⟨h₁, h₃, h₄, hl₁⟩, ⟨h₂, h₅, h₆, hl₂⟩⟩
  have hBound : (∑ z ∈ S, k z ^ 2) ≤ (2 * n) * ∑ z ∈ S, k z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    simpa only [pow_two] using Nat.mul_le_mul_right (k z) (hK z hz)
  change ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => Q u v)).card : ℕ) : ℝ) ≤ _
  calc
    _ ≤ (2 * (n : ℝ)) * ((∑ z ∈ S, k z : ℕ) : ℝ) := by
      exact_mod_cast hEdges.trans hBound
    _ ≤ (2 * (n : ℝ)) * (η / 2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = η * (n : ℝ) ^ 3 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
