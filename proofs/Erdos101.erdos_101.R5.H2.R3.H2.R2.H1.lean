import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos101.erdos_101.R5.H2.R3.H2.R2`
(reduction by bennybuoy, PR 74904).

Average over all subsets `B` of `U`. For `e ∈ E` put `A = insert (x e) (s e) ⊆ U`, of size
`|s e| + 1 ≤ 12`. The map `C ↦ C ∪ s e` sends the subsets of `U \ A` injectively to subsets
`B ⊆ U` with `x e ∉ B` and `s e ⊆ B`, so there are at least `2^|U \ A| ≥ 2^|U| / 4096` such `B`.
Double counting gives `2^|U| * |E| ≤ 4096 * Σ_B |G_B|` with
`G_B = {e ∈ E : x e ∉ B ∧ s e ⊆ B}`, and some `B` has `|E| ≤ 4096 * |G_B|`.
-/

open scoped BigOperators

theorem desk2_card_superset {α : Type} [DecidableEq α] (U A t : Finset α) (hA : A ⊆ U)
    (ht : t ⊆ A) (y : α) (hy : y ∈ A) (hyt : y ∉ t) :
    2 ^ (U \ A).card ≤ (U.powerset.filter (fun B => y ∉ B ∧ t ⊆ B)).card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun C => C ∪ t)
  · intro C hC
    have hC' : C ⊆ U \ A := Finset.mem_powerset.1 hC
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_, Finset.subset_union_right⟩
    · exact Finset.union_subset (hC'.trans Finset.sdiff_subset) (ht.trans hA)
    · intro hyC
      rcases Finset.mem_union.1 hyC with h | h
      · exact (Finset.mem_sdiff.1 (hC' h)).2 hy
      · exact hyt h
  · intro C1 hC1 C2 hC2 heq
    have hd : ∀ C ∈ ((U \ A).powerset : Set (Finset α)), Disjoint C t := by
      intro C hC
      have hC' : C ⊆ U \ A := Finset.mem_powerset.1 hC
      rw [Finset.disjoint_left]
      intro a ha hat
      exact (Finset.mem_sdiff.1 (hC' ha)).2 (ht hat)
    have h1 := Finset.union_sdiff_cancel_right (hd C1 hC1)
    have h2 := Finset.union_sdiff_cancel_right (hd C2 hC2)
    simp only at heq
    rw [← h1, ← h2, heq]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2.H1 := by
  intro α β U E x s hE
  classical
  have hloc : ∀ e ∈ E,
      2 ^ U.card ≤ 4096 * (U.powerset.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card := by
    intro e he
    obtain ⟨hxU, hxs, hsU, hs11⟩ := hE e he
    have hAU : insert (x e) (s e) ⊆ U := Finset.insert_subset hxU hsU
    have hAcard : (insert (x e) (s e)).card = (s e).card + 1 := Finset.card_insert_of_notMem hxs
    have hsplit : 2 ^ U.card = 2 ^ (U \ insert (x e) (s e)).card * 2 ^ (insert (x e) (s e)).card := by
      rw [← pow_add, Finset.card_sdiff_of_subset hAU, Nat.sub_add_cancel (Finset.card_le_card hAU)]
    have hA12 : 2 ^ (insert (x e) (s e)).card ≤ 4096 := by
      calc 2 ^ (insert (x e) (s e)).card ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4096 := by norm_num
    have hle := desk2_card_superset U (insert (x e) (s e)) (s e) hAU (Finset.subset_insert _ _)
      (x e) (Finset.mem_insert_self _ _) hxs
    rw [hsplit, mul_comm 4096]
    exact Nat.mul_le_mul hle hA12
  have hdc : ∑ B ∈ U.powerset, (E.filter (fun e => x e ∉ B ∧ s e ⊆ B)).card
      = ∑ e ∈ E, (U.powerset.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ B ∈ U.powerset, E.card ≤
      ∑ B ∈ U.powerset, 4096 * (E.filter (fun e => x e ∉ B ∧ s e ⊆ B)).card := by
    rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, ← Finset.mul_sum, hdc, Finset.mul_sum]
    calc 2 ^ U.card * E.card = ∑ e ∈ E, 2 ^ U.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E, 4096 * (U.powerset.filter (fun B => x e ∉ B ∧ s e ⊆ B)).card :=
          Finset.sum_le_sum hloc
  obtain ⟨B, hB, hle⟩ := Finset.exists_le_of_sum_le ⟨∅, Finset.empty_mem_powerset U⟩ hsum
  refine ⟨B, Finset.mem_powerset.1 hB, E.filter (fun e => x e ∉ B ∧ s e ⊆ B),
    Finset.filter_subset _ _, hle, ?_⟩
  intro e he
  exact (Finset.mem_filter.1 he).2
