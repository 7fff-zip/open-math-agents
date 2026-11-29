import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6
import Mathlib

/-!
# Minimal algebraic dependencies among generating anchors

The deletion estimate from R1 controls configurations that become locally
independent after a small anchor cut. A maximal disjoint packing of minimal
dependent subsets supplies such a cut or yields a linear-sized packing of a
single cardinality.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- The union of a maximal disjoint family of small minimal failures hits
every small failure. One cardinality class retains at least a thirteenth
of the family. -/
private lemma pack_or_hit {α : Type*} [DecidableEq α] (B : Finset α)
    (independent : Finset α → Prop) (hempty : independent ∅) (m : ℕ) :
    ∃ D ⊆ B, (∀ A ⊆ B \ D, A.card ≤ m → independent A) ∧
      ∃ k ≤ m, ∃ M : Finset (Finset α),
        D.card ≤ m * (m + 1) * M.card ∧
        (M : Set (Finset α)).PairwiseDisjoint id ∧
        ∀ A ∈ M, A ⊆ B ∧ A.card = k ∧ ¬ independent A ∧
          ∀ A' ⊂ A, independent A' := by
  classical
  let candidates := B.powerset.filter fun A =>
    A.card ≤ m ∧ ¬ independent A ∧ ∀ A' ⊂ A, independent A'
  let families := candidates.powerset.filter fun F : Finset (Finset α) =>
    (F : Set (Finset α)).PairwiseDisjoint id
  obtain ⟨F, hF, hmax⟩ := families.exists_max_image Finset.card
    ⟨∅, by simp [families]⟩
  have hdis := (mem_filter.mp hF).2
  have hvalid {A : Finset α} (hA : A ∈ F) :=
    mem_filter.mp (mem_powerset.mp (mem_filter.mp hF).1 hA)
  let D := F.biUnion id
  refine ⟨D, biUnion_subset.mpr (fun A hA => mem_powerset.mp (hvalid hA).1), ?_, ?_⟩
  · intro A hA hsize
    by_contra hbad
    let failures := A.powerset.filter fun Q => ¬ independent Q
    obtain ⟨Q, hQ, hmin⟩ := failures.exists_min_image Finset.card
      ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A), hbad⟩⟩
    have hQA := mem_powerset.mp (mem_filter.mp hQ).1
    have hQmin (R : Finset α) (hRQ : R ⊂ Q) : independent R := by
      by_contra hR
      exact (card_lt_card hRQ).not_ge
        (hmin R (mem_filter.mpr ⟨mem_powerset.mpr (hRQ.subset.trans hQA), hR⟩))
    have hQvalid : Q ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (hQA.trans (hA.trans sdiff_subset)),
        (card_le_card hQA).trans hsize, (mem_filter.mp hQ).2, hQmin⟩
    have hQdis : Disjoint Q D := Finset.disjoint_left.mpr
      fun x hx => (mem_sdiff.mp (hA (hQA hx))).2
    by_cases hQF : Q ∈ F
    · have hEmpty : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        Finset.disjoint_left.mp hQdis hx (mem_biUnion.mpr ⟨Q, hQF, hx⟩)
      subst Q
      exact (mem_filter.mp hQ).2 hempty
    · have hnew : insert Q F ∈ families := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hQvalid
          (mem_powerset.mp (mem_filter.mp hF).1)), ?_⟩
        rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hdis, fun R hR _ => hQdis.mono_right (subset_biUnion_of_mem id hR)⟩
      have hcard := hmax _ hnew
      rw [card_insert_of_notMem hQF] at hcard
      omega
  · obtain ⟨k, hk, hmaxFiber⟩ := (range (m + 1)).exists_max_image
      (fun k => (F.filter fun A => A.card = k).card) ⟨0, by simp⟩
    let M := F.filter fun A => A.card = k
    have hk' : k ≤ m := by simpa using hk
    have hfiber : F.card ≤ (m + 1) * M.card := by
      calc
        F.card = ∑ i ∈ range (m + 1), (F.filter fun A => A.card = i).card :=
          card_eq_sum_card_fiberwise (fun A hA => mem_range.mpr
            (Nat.lt_succ_of_le (hvalid hA).2.1))
        _ ≤ ∑ _i ∈ range (m + 1), M.card := sum_le_sum hmaxFiber
        _ = _ := by simp
    have hD : D.card ≤ m * F.card := by
      calc
        D.card ≤ ∑ A ∈ F, A.card := card_biUnion_le
        _ ≤ ∑ _A ∈ F, m := sum_le_sum (fun A hA => (hvalid hA).2.1)
        _ = _ := by simp [Nat.mul_comm]
    refine ⟨k, hk', M, ?_, ?_, ?_⟩
    · exact hD.trans ((Nat.mul_le_mul_left m hfiber).trans_eq (Nat.mul_assoc ..).symm)
    · intro A hA R hR hne
      exact hdis (mem_filter.mp hA).1 (mem_filter.mp hR).1 hne
    · intro A hA
      obtain ⟨hAF, hkA⟩ := mem_filter.mp hA
      obtain ⟨hAB, _, hdep, hproper⟩ := hvalid hAF
      exact ⟨mem_powerset.mp hAB, hkA, hdep, hproper⟩

/-- Stability of the generic four-line bound under deletion of exceptional anchors. -/
def H1 : Prop :=
  ∀ T B D : Finset ℝ², B ⊆ T → D ⊆ B → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ A : Finset ℝ², A ⊆ B \ D → A.card ≤ 12 →
      AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2)) →
    3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      3 * (B \ D).card.choose 2 + D.card * (1 + 2 * B.card) * T.card

/-- Sparsity with a linear packing of minimal dependence witnesses of one fixed size. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∃ k : ℕ, k ≤ 12 ∧ ∃ M : Finset (Finset ℝ²),
      B.card < 1248 * s * (C + 1) * M.card ∧
      (M : Set (Finset ℝ²)).PairwiseDisjoint id ∧
      ∀ A ∈ M, A ⊆ B ∧ A.card = k ∧
        ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2) ∧
        ∀ A' : Finset ℝ², A' ⊂ A →
          AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A'} × Fin 2 => z.1.val.ofLp z.2)) →
    s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6.H2 := by
  intro stability sparse s C hs
  obtain ⟨N, hN⟩ := sparse s C hs
  refine ⟨max N (2 * s * C + 1), ?_⟩
  intro T B hlarge hcap hBT hbudget _ hgen
  let independent (A : Finset ℝ²) :=
    AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2)
  have hempty : independent ∅ := by
    apply algebraicIndependent_empty_type
  obtain ⟨D, hDB, hhit, k, hk, M, hD, hdis, hM⟩ := pack_or_hit B independent hempty 12
  by_cases hsmall : 8 * s * (C + 1) * D.card ≤ B.card
  · have hlines := stability T B D hBT hDB hcap hgen hhit
    have hchoose : (B \ D).card.choose 2 ≤ C * T.card :=
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (card_le_card sdiff_subset) 2).trans hbudget)
    have hB := card_le_card hBT
    have hcost : 4 * s * (D.card * (1 + 2 * B.card)) ≤ T.card := by
      apply Nat.le_of_mul_le_mul_left (c := 2 * (C + 1)) _ (by positivity)
      nlinarith only [Nat.mul_le_mul_right (1 + 2 * B.card) hsmall, hB, hbudget]
    have hcut : 2 * s * C < T.card :=
      Nat.lt_of_succ_le ((le_max_right N (2 * s * C + 1)).trans hlarge)
    have hpos : 0 < T.card := (Nat.zero_le _).trans_lt hcut
    nlinarith only [Nat.mul_le_mul_left s hlines,
      Nat.mul_le_mul_left (3 * s) hchoose,
      Nat.mul_le_mul_right T.card hcost,
      Nat.mul_lt_mul_of_pos_right hcut hpos, Nat.zero_le (T.card ^ 2)]
  · refine hN T B ((le_max_left _ _).trans hlarge) hcap hBT hbudget hgen
      ⟨k, hk, M, ?_, hdis, hM⟩
    apply (Nat.lt_of_not_ge hsmall).trans_le
    calc
      8 * s * (C + 1) * D.card ≤ 8 * s * (C + 1) * (12 * (12 + 1) * M.card) :=
        Nat.mul_le_mul_left _ hD
      _ = _ := by ring

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3
