import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R7.H2.R4.H1: a rainbow 4-partition with large minimum degree for a dense
-- family of four-point subsets F of Z. First, a pair of subsets (V, W) of Z gives the classes
-- Z \ (V u W), W \ V, V \ W and V n W; counting traces on F, 32 times the number of pairs making F
-- rainbow is 3 4^|Z|, so averaging gives a pair for which a set Q1 of at least 3/32 of the
-- quadruples is rainbow. Then, among the X in Z whose quadruples W(X) (those of Q1 inside X) satisfy
-- |W(X)| >= |Q1| - rho |Z| (|Z| - |X|), a smallest one has every point of X in at least rho |Z|
-- quadruples of W(X), because a point in fewer could be deleted. With rho = 3 eta / 64 the classes
-- cut down to X and Q' = W(X) satisfy all the requirements.

namespace OMAStepE101Rainbow4

open Finset

variable {α : Type*} [DecidableEq α]

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
    (s.powerset.filter (fun V => V ∩ B = U)).card = 2 ^ (s.card - B.card) := by
  have h : (s.powerset.filter (fun V => V ∩ B = U)).card = (s \ B).powerset.card := by
    refine Finset.card_nbij' (fun V => V \ B) (fun W => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.sdiff_subset_sdiff hV.1 le_rfl
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) (hU.trans hB), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (Finset.mem_sdiff.mp (hW hx)).2
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hU hx⟩
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      show V \ B ∪ U = V
      rw [← hV.2, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      show (W ∪ U) \ B = W
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hU hx) hxB
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hW hx)).2⟩
  rw [h, Finset.card_powerset, Finset.card_sdiff_of_subset hB]

/-- The number of `V ⊆ s` meeting the four-point set `B` in exactly two points. -/
theorem card_outer (s B : Finset α) (hB : B ⊆ s) (h4 : B.card = 4) :
    (s.powerset.filter (fun V => (V ∩ B).card = 2)).card = 6 * 2 ^ (s.card - 4) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun V => V ∩ B)
    (s := s.powerset.filter (fun V => (V ∩ B).card = 2)) (t := B.powersetCard 2)
    (fun V hV => by
      have hV' := Finset.mem_filter.mp (Finset.mem_coe.mp hV)
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hV'.2⟩))
  rw [hfib]
  have hc : ∀ U ∈ B.powersetCard 2,
      ((s.powerset.filter (fun V => (V ∩ B).card = 2)).filter (fun V => V ∩ B = U)).card =
        2 ^ (s.card - 4) := by
    intro U hU
    obtain ⟨hUB, hU2⟩ := Finset.mem_powersetCard.mp hU
    rw [Finset.filter_filter, ← h4, ← card_trace s B U hB hUB]
    congr 1
    refine Finset.filter_congr fun V _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h, hU2], h⟩
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, h4, smul_eq_mul]
  rfl

/-- For `V` meeting `B` in two points, the number of `W ⊆ s` meeting both halves in one point. -/
theorem card_inner (s B V : Finset α) (hB : B ⊆ s) (h4 : B.card = 4) (hV : (V ∩ B).card = 2) :
    (s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1)).card =
      4 * 2 ^ (s.card - 4) := by
  have hBV : (B \ V).card = 2 := by
    have : B \ V = B \ (V ∩ B) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, h4, hV]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun W => (W ∩ (V ∩ B), W ∩ (B \ V)))
    (s := s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1))
    (t := (V ∩ B).powersetCard 1 ×ˢ (B \ V).powersetCard 1)
    (fun W hW => by
      have hW' := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hW'.2.1⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hW'.2.2⟩⟩))
  rw [hfib]
  have hc : ∀ U ∈ (V ∩ B).powersetCard 1 ×ˢ (B \ V).powersetCard 1,
      ((s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1)).filter
        (fun W => (W ∩ (V ∩ B), W ∩ (B \ V)) = U)).card = 2 ^ (s.card - 4) := by
    intro U hU
    obtain ⟨hU1, hU2⟩ := Finset.mem_product.mp hU
    obtain ⟨hU1s, hU1c⟩ := Finset.mem_powersetCard.mp hU1
    obtain ⟨hU2s, hU2c⟩ := Finset.mem_powersetCard.mp hU2
    have hsub : U.1 ∪ U.2 ⊆ B := Finset.union_subset (hU1s.trans Finset.inter_subset_right)
      (hU2s.trans Finset.sdiff_subset)
    rw [Finset.filter_filter, ← h4, ← card_trace s B (U.1 ∪ U.2) hB hsub]
    congr 1
    refine Finset.filter_congr fun W _ => ?_
    constructor
    · rintro ⟨_, hWU⟩
      rw [← hWU]
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    · intro h
      have e1 : W ∩ (V ∩ B) = U.1 := by
        ext x
        constructor
        · intro hx
          have hxWB : x ∈ W ∩ B :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩
          rw [h] at hxWB
          rcases Finset.mem_union.mp hxWB with h1 | h2
          · exact h1
          · exact absurd (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
              (Finset.mem_sdiff.mp (hU2s h2)).2
        · intro hx
          have hxB := hU1s hx
          have hxWB : x ∈ W ∩ B := by rw [h]; exact Finset.mem_union_left _ hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxWB).1, hxB⟩
      have e2 : W ∩ (B \ V) = U.2 := by
        ext x
        constructor
        · intro hx
          have hxWB : x ∈ W ∩ B :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1⟩
          rw [h] at hxWB
          rcases Finset.mem_union.mp hxWB with h1 | h2
          · exact absurd (Finset.mem_inter.mp (hU1s h1)).1
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
          · exact h2
        · intro hx
          have hxB := hU2s hx
          have hxWB : x ∈ W ∩ B := by rw [h]; exact Finset.mem_union_right _ hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxWB).1, hxB⟩
      refine ⟨⟨by rw [e1, hU1c], by rw [e2, hU2c]⟩, ?_⟩
      rw [e1, e2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, hV, hBV, smul_eq_mul]
  rfl

/-- Thirty-two times the number of good pairs `(V, W)` for a four-point set is `3 * 4 ^ |s|`. -/
theorem card_good (s B : Finset α) (hB : B ⊆ s) (h4 : B.card = 4) :
    32 * ((s.powerset ×ˢ s.powerset).filter (fun VW : Finset α × Finset α =>
      (VW.1 ∩ B).card = 2 ∧ (VW.2 ∩ (VW.1 ∩ B)).card = 1 ∧ (VW.2 ∩ (B \ VW.1)).card = 1)).card =
      3 * 4 ^ s.card := by
  have hs4 : 4 ≤ s.card := h4 ▸ Finset.card_le_card hB
  have hsplit : ((s.powerset ×ˢ s.powerset).filter (fun VW : Finset α × Finset α =>
      (VW.1 ∩ B).card = 2 ∧ (VW.2 ∩ (VW.1 ∩ B)).card = 1 ∧ (VW.2 ∩ (B \ VW.1)).card = 1)).card =
      ∑ V ∈ s.powerset.filter (fun V => (V ∩ B).card = 2),
        (s.powerset.filter (fun W => (W ∩ (V ∩ B)).card = 1 ∧ (W ∩ (B \ V)).card = 1)).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.card_filter]
    split_ifs with hV
    · refine Finset.sum_congr rfl fun W _ => ?_
      simp only [hV, true_and]
    · rw [Finset.sum_eq_zero]
      intro W _
      rw [if_neg]
      exact fun h => hV h.1
  rw [hsplit, Finset.sum_congr rfl (fun V hV => card_inner s B V hB h4 (Finset.mem_filter.mp hV).2),
    Finset.sum_const, card_outer s B hB h4, smul_eq_mul]
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 4 := ⟨s.card - 4, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_add, show (4 : ℕ) ^ m = 2 ^ m * 2 ^ m by
    rw [← mul_pow]; norm_num]
  ring

/-- A pair `(V, W)` making at least `3/32` of the quadruples rainbow. -/
theorem rainbow_pair (P : Finset α) (Q : Finset (Finset α)) (hQ : ∀ F ∈ Q, F ⊆ P ∧ F.card = 4) :
    ∃ V W : Finset α, V ⊆ P ∧ W ⊆ P ∧ ∃ Q1 ⊆ Q, 3 * Q.card ≤ 32 * Q1.card ∧ ∀ F ∈ Q1,
      ((P \ (V ∪ W)) ∩ F).card = 1 ∧ ((W \ V) ∩ F).card = 1 ∧ ((V \ W) ∩ F).card = 1 ∧
        ((V ∩ W) ∩ F).card = 1 := by
  have hsum : ∑ VW ∈ P.powerset ×ˢ P.powerset, 32 * (Q.filter (fun F =>
      (VW.1 ∩ F).card = 2 ∧ (VW.2 ∩ (VW.1 ∩ F)).card = 1 ∧ (VW.2 ∩ (F \ VW.1)).card = 1)).card =
      ∑ VW ∈ P.powerset ×ˢ P.powerset, 3 * Q.card := by
    rw [← Finset.mul_sum]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_powerset]
    have hq : ∀ F ∈ Q, 32 * ∑ VW ∈ P.powerset ×ˢ P.powerset, (if (VW.1 ∩ F).card = 2 ∧
        (VW.2 ∩ (VW.1 ∩ F)).card = 1 ∧ (VW.2 ∩ (F \ VW.1)).card = 1 then 1 else 0) =
        3 * 4 ^ P.card := by
      intro F hF
      rw [← Finset.card_filter]
      exact card_good P F (hQ F hF).1 (hQ F hF).2
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      show (4 : ℕ) ^ P.card = 2 ^ P.card * 2 ^ P.card by rw [← mul_pow]; norm_num]
    ring
  obtain ⟨VW, hVW, hle⟩ := Finset.exists_le_of_sum_le
    (Finset.Nonempty.product ⟨∅, Finset.empty_mem_powerset P⟩ ⟨∅, Finset.empty_mem_powerset P⟩)
    hsum.symm.le
  obtain ⟨hV, hW⟩ := Finset.mem_product.mp hVW
  refine ⟨VW.1, VW.2, Finset.mem_powerset.mp hV, Finset.mem_powerset.mp hW, _,
    Finset.filter_subset _ _, hle, fun F hF => ?_⟩
  obtain ⟨hFQ, h2, h1a, h1b⟩ := Finset.mem_filter.mp hF
  have hFP := (hQ F hFQ).1
  have hB4 := (hQ F hFQ).2
  have hBV : (F \ VW.1).card = 2 := by
    have : F \ VW.1 = F \ (VW.1 ∩ F) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, hB4, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (P \ (VW.1 ∪ VW.2)) ∩ F = (F \ VW.1) \ (VW.2 ∩ (F \ VW.1)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨_, hx⟩, hxF⟩
        exact ⟨⟨hxF, fun h => hx (Or.inl h)⟩, fun h => hx (Or.inr h.1)⟩
      · rintro ⟨⟨hxF, hxV⟩, hx⟩
        exact ⟨⟨hFP hxF, fun h => h.elim hxV (fun hW' => hx ⟨hW', hxF, hxV⟩)⟩, hxF⟩
    rw [e, Finset.card_sdiff_of_subset Finset.inter_subset_right, hBV, h1b]
  · have e : (VW.2 \ VW.1) ∩ F = VW.2 ∩ (F \ VW.1) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [e, h1b]
  · have e : (VW.1 \ VW.2) ∩ F = (VW.1 ∩ F) \ (VW.2 ∩ (VW.1 ∩ F)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [e, Finset.card_sdiff_of_subset Finset.inter_subset_right, h2, h1a]
  · have e : (VW.1 ∩ VW.2) ∩ F = VW.2 ∩ (VW.1 ∩ F) := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [e, h1a]

/-- A smallest admissible subset has large minimum degree. -/
theorem peel (P : Finset α) (Q1 : Finset (Finset α)) (ρ : ℝ) (hU : ∀ F ∈ Q1, F ⊆ P) :
    ∃ X ⊆ P, (Q1.card : ℝ) - ρ * P.card * (P.card - X.card) ≤
        ((Q1.filter (fun F => F ⊆ X)).card : ℝ) ∧
      ∀ z ∈ X, ρ * P.card ≤ (((Q1.filter (fun F => F ⊆ X)).filter (fun F => z ∈ F)).card : ℝ) := by
  set Fam := P.powerset.filter (fun X : Finset α =>
    (Q1.card : ℝ) - ρ * P.card * (P.card - X.card) ≤ ((Q1.filter (fun F => F ⊆ X)).card : ℝ))
    with hFam
  have hPF : P ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P, ?_⟩
    rw [Finset.filter_true_of_mem hU]
    simp
  obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image Fam Finset.card ⟨P, hPF⟩
  rw [hFam] at hXF
  obtain ⟨hXP, hXpot⟩ := Finset.mem_filter.mp hXF
  have hXP' : X ⊆ P := Finset.mem_powerset.mp hXP
  refine ⟨X, hXP', hXpot, fun z hz => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hW' : Q1.filter (fun F => F ⊆ X.erase z) =
      (Q1.filter (fun F => F ⊆ X)).filter (fun F => ¬ z ∈ F) := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hFQ, hFsub⟩
      exact ⟨⟨hFQ, hFsub.trans (Finset.erase_subset z X)⟩,
        fun hzF => (Finset.notMem_erase z X) (hFsub hzF)⟩
    · rintro ⟨⟨hFQ, hFX⟩, hzF⟩
      exact ⟨hFQ, fun x hx => Finset.mem_erase.mpr ⟨fun h => hzF (h ▸ hx), hFX hx⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Q1.filter (fun F => F ⊆ X)) (fun F => z ∈ F)
  have hmem : X.erase z ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z X).trans hXP'), ?_⟩
    rw [hW', Finset.card_erase_of_mem hz]
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
    have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
      rw [Nat.cast_sub hX1, Nat.cast_one]
    rw [hcast]
    have hsplitR : (((Q1.filter (fun F => F ⊆ X)).filter (fun F => z ∈ F)).card : ℝ) +
        (((Q1.filter (fun F => F ⊆ X)).filter (fun F => ¬ z ∈ F)).card : ℝ) =
        ((Q1.filter (fun F => F ⊆ X)).card : ℝ) := by
      exact_mod_cast hsplit
    nlinarith
  have hle2 := hXmin (X.erase z) hmem
  rw [Finset.card_erase_of_mem hz] at hle2
  have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
  omega

end OMAStepE101Rainbow4

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4.H1 := by
  intro η hη
  refine ⟨3 * η / 64, by positivity, fun Z Q hQ hdense => ?_⟩
  obtain ⟨V, W, hVP, hWP, Q1, hQ1Q, hle, hrain⟩ := OMAStepE101Rainbow4.rainbow_pair Z Q hQ
  obtain ⟨X, hXP', hXpot, hdeg⟩ := OMAStepE101Rainbow4.peel Z Q1 (3 * η / 64)
    (fun F hF => (hQ F (hQ1Q hF)).1)
  have hXle : (X.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hXP'
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hQ1low : (3 : ℝ) * Q.card ≤ 32 * Q1.card := by exact_mod_cast hle
  refine ⟨(Z \ (V ∪ W)) ∩ X, (W \ V) ∩ X, (V \ W) ∩ X, (V ∩ W) ∩ X,
    Q1.filter (fun F => F ⊆ X),
    Finset.inter_subset_right.trans hXP', Finset.inter_subset_right.trans hXP',
    Finset.inter_subset_right.trans hXP', Finset.inter_subset_right.trans hXP',
    (Finset.filter_subset _ _).trans hQ1Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_inter]; tauto)
  · have e1 : 3 / 32 * (η * (Z.card : ℝ) ^ 2) ≤ (Q1.card : ℝ) := by linarith
    have hρP : 0 ≤ 3 * η / 64 * (Z.card : ℝ) := by positivity
    have h1 : 3 * η / 64 * (Z.card : ℝ) * ((Z.card : ℝ) - X.card) ≤
        3 * η / 64 * (Z.card : ℝ) * Z.card :=
      mul_le_mul_of_nonneg_left (by linarith) hρP
    have e2 : 3 * η / 64 * (Z.card : ℝ) * ((Z.card : ℝ) - X.card) ≤
        3 / 64 * (η * (Z.card : ℝ) ^ 2) := by
      calc _ ≤ 3 * η / 64 * (Z.card : ℝ) * Z.card := h1
        _ = 3 / 64 * (η * (Z.card : ℝ) ^ 2) := by ring
    have goal' : 3 / 64 * (η * (Z.card : ℝ) ^ 2) ≤ ((Q1.filter (fun F => F ⊆ X)).card : ℝ) := by
      linarith
    calc 3 * η / 64 * (Z.card : ℝ) ^ 2 = 3 / 64 * (η * (Z.card : ℝ) ^ 2) := by ring
      _ ≤ _ := goal'
  · intro F hF
    obtain ⟨hFQ1, hFX⟩ := Finset.mem_filter.mp hF
    have hFZ := (hQ F (hQ1Q hFQ1)).1
    obtain ⟨r0, r1, r2, r3⟩ := hrain F hFQ1
    have key : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)), F ∩ (C ∩ X) = C ∩ F := by
      intro C
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hxF, hxC, _⟩
        exact ⟨hxC, hxF⟩
      · rintro ⟨hxC, hxF⟩
        exact ⟨hxF, hxC, hFX hxF⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxZ := hFZ hx
      have hxX := hFX hx
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · rw [key]
      exact r0
    · rw [key]
      exact r1
    · rw [key]
      exact r2
    · rw [key]
      exact r3
  · intro z hz
    have hzX : z ∈ X := by
      simp only [Finset.mem_union, Finset.mem_inter] at hz
      rcases hz with ((h | h) | h) | h
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
    exact hdeg z hzX
