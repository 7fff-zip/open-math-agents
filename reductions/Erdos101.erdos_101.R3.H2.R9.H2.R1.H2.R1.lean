import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1

/-! Global separation of anchor secants by sampling independent four-sets. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/- Select vertices independently with probability one half and discard those
with a selected conflict neighbor. Each four-set with disjoint label sets
survives whenever its four vertices are selected and all their conflict
neighbors are omitted. There are at most four times D such neighbors. -/
def H1 : Prop :=
  ∀ (X Y Z : Type) (D : ℕ) (U : Finset X) (A : Finset Z)
    (labels : X → Finset Y) (edge : Z → Finset X),
    (∀ p ∈ U, (labels p).card ≤ D) →
    (∀ m, (U.filter (fun p => m ∈ labels p)).card ≤ 2) →
    (∀ z ∈ A, edge z ⊆ U ∧ (edge z).card = 4 ∧
      ∀ p ∈ edge z, ∀ q ∈ edge z, p ≠ q → Disjoint (labels p) (labels q)) →
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (labels p) (labels q)) ∧
      ∃ F ⊆ A, (∀ z ∈ F, edge z ⊆ V) ∧ A.card ≤ 2 ^ (4 + 4 * D) * F.card

/- Every point is a crossing of anchor secants, but each entire anchor
secant now supports at most one of the crossing points in V. -/
def H2 : Prop :=
  ∀ t C D : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ B V : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun W : Finset ℝ² => affineSpan ℝ (W : Set ℝ²))
    (B ∪ V).card ≤ n → B.card ^ 2 ≤ C * n → Disjoint B V →
    NonCollinearFor 5 ((B ∪ V : Finset ℝ²) : Set ℝ²) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ p ∈ V, (K.filter (fun L => p ∈ L)).card ≤ D) →
    (∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      Disjoint (K.filter (fun L => p ∈ L)) (K.filter (fun L => q ∈ L))) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) → t * F.card < n ^ 2

private lemma retain_line {U V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hVU : V ⊆ U) (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (keep : ∀ x ∈ U, x ∈ L → x ∈ V) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, hc⟩ := hL
  refine ⟨⟨p, keep p hp (he ▸ left_mem_affineSpan_pair ℝ p q),
    q, keep q hq (he ▸ right_mem_affineSpan_pair ℝ p q), hpq, he⟩, ?_⟩
  have eqs : (L : Set ℝ²) ∩ (V : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) :=
    Set.Subset.antisymm (fun _ h => ⟨h.1, hVU h.2⟩) (fun x h => ⟨h.1, keep x h.2 h.1⟩)
  simpa only [eqs] using hc

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1.H2 := by
  intro thin sparse s C D hs
  let k := 2 ^ (4 + 4 * D)
  obtain ⟨N, hN⟩ := sparse (4 * s * k) C D
  refine ⟨N, ?_⟩
  intro T B K hsize hnc hBT hbudget hgen hdeg U hU A hA _
  let labels := fun p : ℝ² => K.filter (fun L => p ∈ L)
  let edge := fun L : AffineSubspace ℝ ℝ² => U.filter (fun p => p ∈ L)
  have load : ∀ m, (U.filter (fun p => m ∈ labels p)).card ≤ 2 := by
    intro m
    by_cases hm : m ∈ K
    · apply le_trans (Finset.card_le_card (t := (T \ B).filter (fun p => p ∈ m)) ?_)
        (OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1.secant_load_le_two hnc hBT hm)
      intro p hp
      obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hU hpU, (Finset.mem_filter.mp hpL).2⟩
    · simp [labels, hm]
  have good : ∀ L ∈ A, edge L ⊆ U ∧ (edge L).card = 4 ∧
      ∀ p ∈ edge L, ∀ q ∈ edge L, p ≠ q → Disjoint (labels p) (labels q) := by
    intro L hL
    refine ⟨Finset.filter_subset .., ?_, ?_⟩
    · have eqs : ((edge L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
        ext p
        simp [edge, and_comm]
      rw [← Set.ncard_coe_finset, eqs]
      exact (hA L hL).1.2
    · intro p hp q hq hpq
      obtain ⟨pu, pl⟩ := Finset.mem_filter.mp hp
      obtain ⟨qu, ql⟩ := Finset.mem_filter.mp hq
      apply Finset.disjoint_left.mpr
      intro M hm hn
      exact ((hA L hL).2 p pu q qu hpq pl ql).1 M
        (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2
  obtain ⟨V, hVU, sep, F, hFA, retained, mass⟩ := thin _ _ _ D U A labels edge
    (fun p hp => hdeg p (hU hp)) load good
  have vsub : V ⊆ T \ B := hVU.trans hU
  have sub : B ∪ V ⊆ T := Finset.union_subset hBT (vsub.trans Finset.sdiff_subset)
  have small := hN T.card hsize B V (Finset.card_le_card sub) hbudget
    (Finset.disjoint_left.mpr fun p hp hv => (Finset.mem_sdiff.mp (vsub hv)).2 hp)
    (fun W hw => hnc W (hw.trans (show ((B ∪ V : Finset ℝ²) : Set ℝ²) ⊆ T from sub)))
    (fun p hp => (hgen p (Finset.mem_sdiff.mp (vsub hp)).1).resolve_left
      (Finset.mem_sdiff.mp (vsub hp)).2)
    (fun p hp => hdeg p (vsub hp)) sep F
  have rich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro L hL
    exact retain_line hVU (hA L (hFA hL)).1 (fun x hx hl =>
      retained L hL (Finset.mem_filter.mpr ⟨hx, hl⟩))
  calc
    4 * s * A.card ≤ 4 * s * (k * F.card) := Nat.mul_le_mul_left _ mass
    _ = 4 * s * k * F.card := (Nat.mul_assoc ..).symm
    _ < T.card ^ 2 := small rich

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1
