import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5
import Mathlib

-- Step Erdos101.erdos_101.R9.H2.R5.H1: a balanced (2, 2) split with large minimum degree. Each w in W
-- meets V in a four-point set C w. Averaging over A inside V: a fixed four-point set meets A in
-- exactly two points for 6 * 2 ^ (|V| - 4) choices of A, a 3/8 share, so some A splits at least 3/8 of
-- the sets C w evenly between A and V \ A. Then, among the X inside V whose fully contained balanced
-- sets W(X) satisfy |W(X)| >= |W1| - rho |V| (|V| - |X|), a smallest one has every point of X in at
-- least rho |V| sets of W(X), since a point in fewer could be deleted. With rho = 3 eps / 16 the
-- parts A n X and (V \ A) n X and W' = W(X) satisfy all requirements.

namespace OMAStepE101Balanced

open Finset

variable {α ι : Type*} [DecidableEq α]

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

/-- Some `A ⊆ V` splits at least `3/8` of the four-point sets evenly. -/
theorem balanced_set (V : Finset α) (I : Finset ι) (C : ι → Finset α)
    (hC : ∀ w ∈ I, C w ⊆ V ∧ (C w).card = 4) :
    ∃ A ⊆ V, 3 * I.card ≤ 8 * (I.filter (fun w => (A ∩ C w).card = 2)).card := by
  have hsum : ∑ A ∈ V.powerset, 3 * I.card ≤
      ∑ A ∈ V.powerset, 8 * (I.filter (fun w => (A ∩ C w).card = 2)).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ V.card * (3 * I.card) = ∑ w ∈ I, 3 * 2 ^ V.card := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ w ∈ I, 8 * ∑ A ∈ V.powerset, if (A ∩ C w).card = 2 then 1 else 0 := by
          apply sum_le_sum
          intro w hw
          rw [← card_filter, card_outer V (C w) (hC w hw).1 (hC w hw).2]
          have h4 : 4 ≤ V.card := by
            have := card_le_card (hC w hw).1
            rw [(hC w hw).2] at this
            exact this
          have e : 2 ^ V.card = 2 ^ (V.card - 4) * 16 := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
            congr 1
            omega
          rw [e]
          ring_nf
          exact le_refl _
  obtain ⟨A, hA, hle⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset V⟩ hsum
  exact ⟨A, mem_powerset.mp hA, hle⟩

/-- A smallest admissible subset has large minimum degree (indexed version). -/
theorem peel (P : Finset α) (I1 : Finset ι) (C : ι → Finset α) (ρ : ℝ)
    (hU : ∀ w ∈ I1, C w ⊆ P) :
    ∃ X ⊆ P, (I1.card : ℝ) - ρ * P.card * (P.card - X.card) ≤
        ((I1.filter (fun w => C w ⊆ X)).card : ℝ) ∧
      ∀ z ∈ X, ρ * P.card ≤
        (((I1.filter (fun w => C w ⊆ X)).filter (fun w => z ∈ C w)).card : ℝ) := by
  set Fam := P.powerset.filter (fun X : Finset α =>
    (I1.card : ℝ) - ρ * P.card * (P.card - X.card) ≤ ((I1.filter (fun w => C w ⊆ X)).card : ℝ))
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
  have hlt' : (((I1.filter (fun w => C w ⊆ X)).filter (fun w => z ∈ C w)).card : ℝ) <
      ρ * P.card := not_le.mp hlt
  have hW' : I1.filter (fun w => C w ⊆ X.erase z) =
      (I1.filter (fun w => C w ⊆ X)).filter (fun w => ¬ z ∈ C w) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hwI, hwsub⟩
      exact ⟨⟨hwI, hwsub.trans (Finset.erase_subset z X)⟩,
        fun hzw => (Finset.notMem_erase z X) (hwsub hzw)⟩
    · rintro ⟨⟨hwI, hwX⟩, hzw⟩
      exact ⟨hwI, fun x hx => Finset.mem_erase.mpr ⟨fun h => hzw (h ▸ hx), hwX hx⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := I1.filter (fun w => C w ⊆ X)) (fun w => z ∈ C w)
  have hmem : X.erase z ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z X).trans hXP'), ?_⟩
    rw [hW', Finset.card_erase_of_mem hz]
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
    have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
      rw [Nat.cast_sub hX1, Nat.cast_one]
    rw [hcast]
    have hsplitR : (((I1.filter (fun w => C w ⊆ X)).filter (fun w => z ∈ C w)).card : ℝ) +
        (((I1.filter (fun w => C w ⊆ X)).filter (fun w => ¬ z ∈ C w)).card : ℝ) =
        ((I1.filter (fun w => C w ⊆ X)).card : ℝ) := by
      exact_mod_cast hsplit
    nlinarith
  have hle2 := hXmin (X.erase z) hmem
  rw [Finset.card_erase_of_mem hz] at hle2
  have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
  omega

end OMAStepE101Balanced

open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5.H1 := by
  intro ε hε
  refine ⟨3 * ε / 16, by positivity, fun V W hW hdense => ?_⟩
  set C : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) :=
    fun w => V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) with hCdef
  have hC : ∀ w ∈ W, C w ⊆ V ∧ (C w).card = 4 := fun w hw => ⟨filter_subset _ _, (hW w hw).2⟩
  obtain ⟨A, hAV, hbal⟩ := OMAStepE101Balanced.balanced_set V W C hC
  set W1 := W.filter (fun w => (A ∩ C w).card = 2) with hW1
  obtain ⟨X, hXV, hXpot, hdeg⟩ := OMAStepE101Balanced.peel V W1 C (3 * ε / 16)
    (fun w hw => (hC w (mem_filter.mp hw).1).1)
  have hXle : (X.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hXV
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hbalR : (3 : ℝ) * W.card ≤ 8 * W1.card := by exact_mod_cast hbal
  have hkey : ∀ w ∈ W1.filter (fun w => C w ⊆ X), ∀ Y ⊆ V,
      (Y ∩ X).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) = Y ∩ C w := by
    intro w hw Y hY
    have hCX := (mem_filter.mp hw).2
    ext v
    simp only [mem_filter, mem_inter, hCdef]
    constructor
    · rintro ⟨⟨hvY, _⟩, hv⟩
      exact ⟨hvY, hY hvY, hv⟩
    · rintro ⟨hvY, hvV, hv⟩
      exact ⟨⟨hvY, hCX (mem_filter.mpr ⟨hvV, hv⟩)⟩, hv⟩
  refine ⟨A ∩ X, (V \ A) ∩ X, W1.filter (fun w => C w ⊆ X), inter_subset_left.trans hAV,
    inter_subset_left.trans sdiff_subset, ?_, (filter_subset _ _).trans (filter_subset _ _), ?_,
    ?_, ?_⟩
  · rw [disjoint_left]
    intro v hv1 hv2
    exact (mem_sdiff.mp (mem_inter.mp hv2).1).2 (mem_inter.mp hv1).1
  · have e1 : 3 / 8 * (ε * (V.card : ℝ) ^ 2) ≤ (W1.card : ℝ) := by nlinarith
    have hρP : 0 ≤ 3 * ε / 16 * (V.card : ℝ) := by positivity
    have h1 : 3 * ε / 16 * (V.card : ℝ) * ((V.card : ℝ) - X.card) ≤
        3 * ε / 16 * (V.card : ℝ) * V.card :=
      mul_le_mul_of_nonneg_left (by linarith) hρP
    nlinarith
  · intro w hw
    have hwW1 := (mem_filter.mp hw).1
    have hA2 := (mem_filter.mp hwW1).2
    have hC4 := (hC w (mem_filter.mp hwW1).1).2
    constructor
    · rw [hkey w hw A hAV, hA2]
    · rw [hkey w hw (V \ A) sdiff_subset]
      have e : (V \ A) ∩ C w = C w \ (A ∩ C w) := by
        ext v
        simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨⟨_, hvA⟩, hvC⟩
          exact ⟨hvC, fun h => hvA h.1⟩
        · rintro ⟨hvC, hv⟩
          exact ⟨⟨(hC w (mem_filter.mp hwW1).1).1 hvC, fun hvA => hv ⟨hvA, hvC⟩⟩, hvC⟩
      rw [e, card_sdiff_of_subset inter_subset_right, hC4, hA2]
  · intro v hv
    have hvX : v ∈ X := by
      rcases mem_union.mp hv with h | h
      · exact (mem_inter.mp h).2
      · exact (mem_inter.mp h).2
    have hvV := hXV hvX
    have hd := hdeg v hvX
    have e : (W1.filter (fun w => C w ⊆ X)).filter (fun w => v ∈ C w) =
        (W1.filter (fun w => C w ⊆ X)).filter
          (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
      apply filter_congr
      intro w _
      simp only [hCdef, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hvV, h⟩⟩
    rw [e] at hd
    exact hd
