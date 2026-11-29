import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! Coordinatize the one-quadruple weight-16 configuration into the canonical 111-point
layout (16 grid points, 1 quadruple point, 6 vertical double points, 24 horizontal private
points, 16 vertical private points, 48 zero-heavy points) and break row symmetry on the
derangement induced at the double point q_{2,3} into its two S_4 conjugacy classes. -/
-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  let L := Fin 4 ⊕ Fin 4
  let Q := {e : Fin 4 × Fin 4 // e.1 < e.2}
  let P := ((Fin 4 × Fin 4) ⊕ (Unit ⊕ (Q ⊕ ((Fin 4 × Fin 6) ⊕ (Fin 4 × Fin 4))))) ⊕ Fin 48
  let U : Finset P := univ.filter fun x => ∃ a b : Fin 4, x = .inl (.inl (a, b))
  let A (M : L ⊕ Fin 72 → P → Bool) (p : P) := (univ.filter fun l : L => M (.inl l) p = true).card
  let B (M : L ⊕ Fin 72 → P → Bool) (p : P) := (univ.filter fun l : Fin 72 => M (.inr l) p = true).card
  ¬ ∃ M : L ⊕ Fin 72 → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ b : Fin 72, (U.filter fun p => M (.inr b) p = true).card = 2) ∧
    (∀ p ∈ U, A M p = 2 ∧ B M p = 9) ∧
    (∀ p ∉ U, 2 * A M p + B M p = 8) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
    (∀ a b j, M (.inl (.inl a)) (.inl (.inl (b, j))) = decide (a = b)) ∧
    (∀ a b j, M (.inl (.inr a)) (.inl (.inl (j, b))) = decide (a = b)) ∧
    (∀ a, M (.inl (.inl a)) (.inl (.inr (.inl ()))) = true ∧ M (.inl (.inr a)) (.inl (.inr (.inl ()))) = false) ∧
    (∀ a (e : Q), M (.inl (.inl a)) (.inl (.inr (.inr (.inl e)))) = false ∧
      M (.inl (.inr a)) (.inl (.inr (.inr (.inl e)))) = decide (a = e.1.1 ∨ a = e.1.2)) ∧
    (∀ a b i, M (.inl (.inl a)) (.inl (.inr (.inr (.inr (.inl (b, i)))))) = decide (a = b) ∧
      M (.inl (.inr a)) (.inl (.inr (.inr (.inr (.inl (b, i)))))) = false) ∧
    (∀ a b i, M (.inl (.inl a)) (.inl (.inr (.inr (.inr (.inr (b, i)))))) = false ∧
      M (.inl (.inr a)) (.inl (.inr (.inr (.inr (.inr (b, i)))))) = decide (a = b)) ∧
    (∀ a i, M (.inl a) (.inr i) = false) ∧
    ∀ a : Fin 4,
      M (.inr ⟨a.val, by omega⟩) (.inl (.inr (.inr (.inl ⟨(2, 3), by decide⟩)))) = true ∧
      M (.inr ⟨a.val, by omega⟩) (.inl (.inl (a, 0))) = true ∧
      M (.inr ⟨a.val, by omega⟩) (.inl (.inl (a + 1, 1))) = true

def H2 : Prop :=
  let L := Fin 4 ⊕ Fin 4
  let Q := {e : Fin 4 × Fin 4 // e.1 < e.2}
  let P := ((Fin 4 × Fin 4) ⊕ (Unit ⊕ (Q ⊕ ((Fin 4 × Fin 6) ⊕ (Fin 4 × Fin 4))))) ⊕ Fin 48
  let U : Finset P := univ.filter fun x => ∃ a b : Fin 4, x = .inl (.inl (a, b))
  let A (M : L ⊕ Fin 72 → P → Bool) (p : P) := (univ.filter fun l : L => M (.inl l) p = true).card
  let B (M : L ⊕ Fin 72 → P → Bool) (p : P) := (univ.filter fun l : Fin 72 => M (.inr l) p = true).card
  ¬ ∃ M : L ⊕ Fin 72 → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ b : Fin 72, (U.filter fun p => M (.inr b) p = true).card = 2) ∧
    (∀ p ∈ U, A M p = 2 ∧ B M p = 9) ∧
    (∀ p ∉ U, 2 * A M p + B M p = 8) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
    (∀ a b j, M (.inl (.inl a)) (.inl (.inl (b, j))) = decide (a = b)) ∧
    (∀ a b j, M (.inl (.inr a)) (.inl (.inl (j, b))) = decide (a = b)) ∧
    (∀ a, M (.inl (.inl a)) (.inl (.inr (.inl ()))) = true ∧ M (.inl (.inr a)) (.inl (.inr (.inl ()))) = false) ∧
    (∀ a (e : Q), M (.inl (.inl a)) (.inl (.inr (.inr (.inl e)))) = false ∧
      M (.inl (.inr a)) (.inl (.inr (.inr (.inl e)))) = decide (a = e.1.1 ∨ a = e.1.2)) ∧
    (∀ a b i, M (.inl (.inl a)) (.inl (.inr (.inr (.inr (.inl (b, i)))))) = decide (a = b) ∧
      M (.inl (.inr a)) (.inl (.inr (.inr (.inr (.inl (b, i)))))) = false) ∧
    (∀ a b i, M (.inl (.inl a)) (.inl (.inr (.inr (.inr (.inr (b, i)))))) = false ∧
      M (.inl (.inr a)) (.inl (.inr (.inr (.inr (.inr (b, i)))))) = decide (a = b)) ∧
    (∀ a i, M (.inl a) (.inr i) = false) ∧
    ∀ a : Fin 4,
      M (.inr ⟨a.val, by omega⟩) (.inl (.inr (.inr (.inl ⟨(2, 3), by decide⟩)))) = true ∧
      M (.inr ⟨a.val, by omega⟩) (.inl (.inl (a, 0))) = true ∧
      M (.inr ⟨a.val, by omega⟩) (.inl (.inl (if a.val % 2 = 0 then a + 1 else a - 1, 1))) = true

lemma derangement_conjugacy (σ : Equiv.Perm (Fin 4)) (h : ∀ a : Fin 4, σ a ≠ a) :
    ∃ ρ : Equiv.Perm (Fin 4),
      (∀ a : Fin 4, ρ (σ (ρ.symm a)) = a + 1) ∨
      (∀ a : Fin 4, ρ (σ (ρ.symm a)) = if a.val % 2 = 0 then a + 1 else a - 1) := by
  revert σ h
  decide

lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := filter_map (s := univ) (p := P) (f := e.toEmbedding)
  rw [map_univ_equiv] at mapped
  rw [mapped, card_map]
  rfl

lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

lemma card_Q : Fintype.card {e : Fin 4 × Fin 4 // e.1 < e.2} = 6 := by decide

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hCycle hInvol
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2
  dsimp only
  rintro ⟨M, S, cardS, rows, heavyS, lightS, inside, outside, rowPairs, colPairs, p, hp, four, side, noTriple⟩
  let C : Finset (Fin 8) := univ.filter fun a => M (.inl a) p = true
  have cardC : C.card = 4 := four
  have cardComplC : (univ.filter fun a : Fin 8 => a ∉ C).card = 4 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 8))) (p := fun a => a ∈ C)
    have h2 : (univ.filter fun a : Fin 8 => a ∈ C).card = 4 := by simpa using cardC
    rw [card_univ, Fintype.card_fin] at h1
    omega
  let eC : Fin 4 ≃ {a : Fin 8 // a ∈ C} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype] using cardC)).symm
  let eD : Fin 4 ≃ {a : Fin 8 // a ∉ C} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype] using cardComplC)).symm
  let L := Fin 4 ⊕ Fin 4
  let Q := {e : Fin 4 × Fin 4 // e.1 < e.2}
  let P := ((Fin 4 × Fin 4) ⊕ (Unit ⊕ (Q ⊕ ((Fin 4 × Fin 6) ⊕ (Fin 4 × Fin 4))))) ⊕ Fin 48
  let eL0 : L ≃ Fin 8 := (Equiv.sumCongr eC eD).trans (Equiv.sumCompl (· ∈ C))
  have eL0_inl_mem (a : Fin 4) : eL0 (.inl a) ∈ C := by
    change (eC a).1 ∈ C
    exact (eC a).2
  have eL0_inr_not_mem (b : Fin 4) : eL0 (.inr b) ∉ C := by
    change (eD b).1 ∉ C
    exact (eD b).2
  have on_p_iff (a : Fin 8) : M (.inl a) p = true ↔ a ∈ C := by simp [C]
  have row_unique (l m : Fin 8 ⊕ Fin 72) (h : l ≠ m) (x y : Fin 111)
      (hx : M l x = true ∧ M m x = true) (hy : M l y = true ∧ M m y = true) : x = y := by
    obtain ⟨_, _, u⟩ := rowPairs l m h
    exact (u x hx).trans (u y hy).symm
  -- Grid points in S indexed by Fin 4 × Fin 4
  have grid_ex (ab : Fin 4 × Fin 4) :
      ∃ x ∈ S, M (.inl (eL0 (.inl ab.1))) x = true ∧ M (.inl (eL0 (.inr ab.2))) x = true := by
    have hne : (.inl (eL0 (.inl ab.1)) : Fin 8 ⊕ Fin 72) ≠ .inl (eL0 (.inr ab.2)) := by
      intro h
      exact absurd (eL0.injective (Sum.inl.inj h)) (by simp)
    obtain ⟨x, hx, _⟩ := rowPairs _ _ hne
    have hxS : x ∈ S := by
      by_contra hnot
      have hiff := (side _ _ (fun h => hne (congrArg Sum.inl h))).mp ⟨x, hnot, hx⟩
      exact eL0_inr_not_mem ab.2 (hiff.mp (eL0_inl_mem ab.1))
    exact ⟨x, hxS, hx⟩
  let gridPt (ab : Fin 4 × Fin 4) : ↥S := ⟨Classical.choose (grid_ex ab), (Classical.choose_spec (grid_ex ab)).1⟩
  have gridPt_spec (ab : Fin 4 × Fin 4) :
      M (.inl (eL0 (.inl ab.1))) (gridPt ab).1 = true ∧
      M (.inl (eL0 (.inr ab.2))) (gridPt ab).1 = true :=
    (Classical.choose_spec (grid_ex ab)).2
  have gridPt_inj : Function.Injective gridPt := by
    intro ab cd heq
    have hval : (gridPt ab).1 = (gridPt cd).1 := congrArg Subtype.val heq
    have h1 : ab.1 = cd.1 := by
      by_contra hne
      have hneL : (.inl (eL0 (.inl ab.1)) : Fin 8 ⊕ Fin 72) ≠ .inl (eL0 (.inl cd.1)) :=
        fun h => hne (Sum.inl.inj (eL0.injective (Sum.inl.inj h)))
      have heqp : (gridPt ab).1 = p := row_unique _ _ hneL _ _
        ⟨(gridPt_spec ab).1, hval ▸ (gridPt_spec cd).1⟩
        ⟨(on_p_iff _).mpr (eL0_inl_mem ab.1), (on_p_iff _).mpr (eL0_inl_mem cd.1)⟩
      exact hp (heqp ▸ (gridPt ab).2)
    have h2 : ab.2 = cd.2 := by
      by_contra hne
      have hne8 : eL0 (.inr ab.2) ≠ eL0 (.inr cd.2) :=
        fun h => hne (Sum.inr.inj (eL0.injective h))
      obtain ⟨q, hq, hqm⟩ := (side _ _ hne8).mpr
        ⟨fun h => absurd h (eL0_inr_not_mem ab.2), fun h => absurd h (eL0_inr_not_mem cd.2)⟩
      have heqq : (gridPt ab).1 = q := row_unique _ _ (fun h => hne8 (Sum.inl.inj h)) _ _
        ⟨(gridPt_spec ab).2, hval ▸ (gridPt_spec cd).2⟩ hqm
      exact hq (heqq ▸ (gridPt ab).2)
    exact Prod.ext h1 h2
  have gridPt_bij : Function.Bijective gridPt :=
    (Fintype.bijective_iff_injective_and_card gridPt).mpr
      ⟨gridPt_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, cardS]⟩
  let grid : Fin 4 × Fin 4 ≃ ↥S := Equiv.ofBijective gridPt gridPt_bij
  have grid_heavy_H (a b j : Fin 4) :
      M (.inl (eL0 (.inl a))) (grid (b, j)).1 = decide (a = b) := by
    by_cases hab : a = b
    · subst hab; simpa [grid] using (gridPt_spec (a, j)).1
    · rw [decide_eq_false hab]
      cases hv : M (.inl (eL0 (.inl a))) (grid (b, j)).1 with
      | false => rfl
      | true =>
        have hne : (.inl (eL0 (.inl a)) : Fin 8 ⊕ Fin 72) ≠ .inl (eL0 (.inl b)) :=
          fun h => hab (Sum.inl.inj (eL0.injective (Sum.inl.inj h)))
        have heqp : (grid (b, j)).1 = p := row_unique _ _ hne _ _
          ⟨hv, (gridPt_spec (b, j)).1⟩
          ⟨(on_p_iff _).mpr (eL0_inl_mem a), (on_p_iff _).mpr (eL0_inl_mem b)⟩
        exact False.elim (hp (heqp ▸ (grid (b, j)).2))
  have grid_heavy_V (a b j : Fin 4) :
      M (.inl (eL0 (.inr a))) (grid (j, b)).1 = decide (a = b) := by
    by_cases hab : a = b
    · subst hab; simpa [grid] using (gridPt_spec (j, a)).2
    · rw [decide_eq_false hab]
      cases hv : M (.inl (eL0 (.inr a))) (grid (j, b)).1 with
      | false => rfl
      | true =>
        have hne8 : eL0 (.inr a) ≠ eL0 (.inr b) :=
          fun h => hab (Sum.inr.inj (eL0.injective h))
        obtain ⟨q, hq, hqm⟩ := (side _ _ hne8).mpr
          ⟨fun h => absurd h (eL0_inr_not_mem a), fun h => absurd h (eL0_inr_not_mem b)⟩
        have heqq : (grid (j, b)).1 = q := row_unique _ _ (fun h => hne8 (Sum.inl.inj h)) _ _
          ⟨hv, (gridPt_spec (j, b)).2⟩ hqm
        exact False.elim (hq (heqq ▸ (grid (j, b)).2))
  -- Exterior heavy support in L
  let Hsup (x : Fin 111) : Finset L := univ.filter fun l : L => M (.inl (eL0 l)) x = true
  have Hsup_card (x : Fin 111) : (Hsup x).card = (univ.filter fun a : Fin 8 => M (.inl a) x = true).card :=
    card_filter_relabel eL0 (fun a => M (.inl a) x = true)
  -- Double points dbl : Q → Fin 111
  have dbl_ex (e : Q) :
      ∃ q ∉ S, M (.inl (eL0 (.inr e.1.1))) q = true ∧ M (.inl (eL0 (.inr e.1.2))) q = true := by
    have hne : eL0 (.inr e.1.1) ≠ eL0 (.inr e.1.2) :=
      fun h => ne_of_lt e.2 (Sum.inr.inj (eL0.injective h))
    exact (side _ _ hne).mpr
      ⟨fun h => absurd h (eL0_inr_not_mem e.1.1), fun h => absurd h (eL0_inr_not_mem e.1.2)⟩
  let dbl (e : Q) : Fin 111 := Classical.choose (dbl_ex e)
  have dbl_out (e : Q) : dbl e ∉ S := (Classical.choose_spec (dbl_ex e)).1
  have dbl_on (e : Q) :
      M (.inl (eL0 (.inr e.1.1))) (dbl e) = true ∧ M (.inl (eL0 (.inr e.1.2))) (dbl e) = true :=
    (Classical.choose_spec (dbl_ex e)).2
  have dbl_ne_p (e : Q) : dbl e ≠ p := by
    intro h
    have h1 := (dbl_on e).1
    rw [h, on_p_iff] at h1
    exact eL0_inr_not_mem e.1.1 h1
  have dbl_Hsup (e : Q) : Hsup (dbl e) = {.inr e.1.1, .inr e.1.2} := by
    have hsub : ({.inr e.1.1, .inr e.1.2} : Finset L) ⊆ Hsup (dbl e) := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, (dbl_on e).1⟩
      · exact mem_filter.mpr ⟨mem_univ _, (dbl_on e).2⟩
    have hle : (Hsup (dbl e)).card ≤ 2 := by
      rw [Hsup_card]
      exact noTriple (dbl e) (dbl_out e) (dbl_ne_p e)
    have hpair : ({.inr e.1.1, .inr e.1.2} : Finset L).card = 2 :=
      card_pair (fun h => ne_of_lt e.2 (Sum.inr.inj h))
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have dbl_inj : Function.Injective dbl := by
    intro e1 e2 heq
    have hs : ({.inr e1.1.1, .inr e1.1.2} : Finset L) = {.inr e2.1.1, .inr e2.1.2} := by
      rw [← dbl_Hsup e1, ← dbl_Hsup e2, heq]
    have h1 : (Sum.inr e1.1.1 : L) ∈ ({.inr e2.1.1, .inr e2.1.2} : Finset L) := by
      rw [← hs]; simp
    have h2 : (Sum.inr e1.1.2 : L) ∈ ({.inr e2.1.1, .inr e2.1.2} : Finset L) := by
      rw [← hs]; simp
    simp only [mem_insert, mem_singleton, Sum.inr.injEq] at h1 h2
    apply Subtype.ext
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (ne_of_lt e1.2 (h1.trans h2.symm))
    · exact Prod.ext h1 h2
    · have hlt1 := e1.2; rw [h1, h2] at hlt1; exact False.elim (lt_asymm hlt1 e2.2)
    · exact False.elim (ne_of_lt e1.2 (h1.trans h2.symm))
  -- Classify every exterior point x ∉ S
  have Hsup_p : Hsup p = univ.filter fun l : L => ∃ a : Fin 4, l = .inl a := by
    ext l
    cases l with
    | inl a => simp [Hsup, on_p_iff, eL0_inl_mem]
    | inr b => simp [Hsup, on_p_iff, eL0_inr_not_mem]
  have ext_class (x : Fin 111) (hx : x ∉ S) :
      x = p ∨ (∃ e : Q, x = dbl e) ∨ (∃ a : Fin 4, Hsup x = {.inl a}) ∨
      (∃ b : Fin 4, Hsup x = {.inr b}) ∨ Hsup x = ∅ := by
    by_cases hxp : x = p
    · exact Or.inl hxp
    have hle : (Hsup x).card ≤ 2 := by rw [Hsup_card]; exact noTriple x hx hxp
    rcases (by omega : (Hsup x).card = 0 ∨ (Hsup x).card = 1 ∨ (Hsup x).card = 2) with h0 | h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (card_eq_zero.mp h0))))
    · obtain ⟨l, hl⟩ := card_eq_one.mp h1
      cases l with
      | inl a => exact Or.inr (Or.inr (Or.inl ⟨a, hl⟩))
      | inr b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hl⟩)))
    · obtain ⟨l1, l2, hne, hl⟩ := card_eq_two.mp h2
      have hm1 : l1 ∈ Hsup x := hl ▸ mem_insert_self l1 {l2}
      have hm2 : l2 ∈ Hsup x := hl ▸ mem_insert_of_mem (mem_singleton_self l2)
      have on1 : M (.inl (eL0 l1)) x = true := (mem_filter.mp hm1).2
      have on2 : M (.inl (eL0 l2)) x = true := (mem_filter.mp hm2).2
      have hne8 : eL0 l1 ≠ eL0 l2 := fun h => hne (eL0.injective h)
      have hsame := (side _ _ hne8).mp ⟨x, hx, on1, on2⟩
      cases l1 with
      | inl a1 =>
        cases l2 with
        | inl a2 =>
          have : x = p := row_unique _ _ (fun h => hne8 (Sum.inl.inj h)) _ _ ⟨on1, on2⟩
            ⟨(on_p_iff _).mpr (eL0_inl_mem a1), (on_p_iff _).mpr (eL0_inl_mem a2)⟩
          exact Or.inl this
        | inr b2 => exact False.elim (eL0_inr_not_mem b2 (hsame.mp (eL0_inl_mem a1)))
      | inr b1 =>
        cases l2 with
        | inl a2 => exact False.elim (eL0_inr_not_mem b1 (hsame.mpr (eL0_inl_mem a2)))
        | inr b2 =>
          have hbne : b1 ≠ b2 := fun h => hne (congrArg Sum.inr h)
          rcases lt_or_gt_of_ne hbne with hlt | hgt
          · let e : Q := ⟨(b1, b2), hlt⟩
            have : x = dbl e := row_unique _ _ (fun h => hne8 (Sum.inl.inj h)) _ _ ⟨on1, on2⟩ (dbl_on e)
            exact Or.inr (Or.inl ⟨e, this⟩)
          · let e : Q := ⟨(b2, b1), hgt⟩
            have : x = dbl e := row_unique _ _ (fun h => hne8.symm (Sum.inl.inj h)) _ _ ⟨on2, on1⟩ (dbl_on e)
            exact Or.inr (Or.inl ⟨e, this⟩)
  -- Private points on H and V, and zero-heavy points
  let privH (a : Fin 4) : Finset (Fin 111) := univ.filter fun x => x ∉ S ∧ Hsup x = {.inl a}
  let privV (b : Fin 4) : Finset (Fin 111) := univ.filter fun x => x ∉ S ∧ Hsup x = {.inr b}
  let zeros : Finset (Fin 111) := univ.filter fun x => x ∉ S ∧ Hsup x = ∅
  have card_privH (a : Fin 4) : (privH a).card = 6 := by
    let rowA := univ.filter fun x : Fin 111 => M (.inl (eL0 (.inl a))) x = true
    have hrow : rowA.card = 11 := rows (.inl (eL0 (.inl a)))
    let inS := S.filter fun x => M (.inl (eL0 (.inl a))) x = true
    have hinS : inS.card = 4 := heavyS (eL0 (.inl a))
    have hpart : rowA = inS ∪ ({p} ∪ privH a) := by
      ext x
      simp only [rowA, inS, privH, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hon
        by_cases hxS : x ∈ S
        · exact Or.inl ⟨hxS, hon⟩
        · right
          rcases ext_class x hxS with rfl | ⟨e, rfl⟩ | ⟨a', ha'⟩ | ⟨b', hb'⟩ | h0
          · exact Or.inl rfl
          · have hmem : (.inl a : L) ∈ Hsup (dbl e) := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [dbl_Hsup e] at hmem; simp at hmem
          · have hmem : (.inl a : L) ∈ Hsup x := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [ha', mem_singleton] at hmem
            have : a = a' := Sum.inl.inj hmem
            subst this; exact Or.inr ⟨hxS, ha'⟩
          · have hmem : (.inl a : L) ∈ Hsup x := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [hb', mem_singleton] at hmem; cases hmem
          · have hmem : (.inl a : L) ∈ Hsup x := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [h0] at hmem; simp at hmem
      · rintro (⟨_, hon⟩ | rfl | ⟨_, ha⟩)
        · exact hon
        · exact (on_p_iff _).mpr (eL0_inl_mem a)
        · have : (.inl a : L) ∈ Hsup x := ha ▸ mem_singleton_self _
          exact (mem_filter.mp this).2
    have hd1 : Disjoint inS ({p} ∪ privH a) := by
      rw [disjoint_left]
      intro x hx1 hx2
      have hxS : x ∈ S := (mem_filter.mp hx1).1
      rcases mem_union.mp hx2 with hp' | hpr
      · exact hp (mem_singleton.mp hp' ▸ hxS)
      · exact (mem_filter.mp hpr).2.1 hxS
    have hd2 : Disjoint ({p} : Finset (Fin 111)) (privH a) := by
      rw [disjoint_singleton_left]
      intro hmem
      have hcard := congrArg Finset.card (mem_filter.mp hmem).2.2
      rw [Hsup_card, card_singleton] at hcard
      omega
    rw [hpart, card_union_of_disjoint hd1, card_union_of_disjoint hd2, hinS, card_singleton] at hrow
    omega
  have card_privV (b : Fin 4) : (privV b).card = 4 := by
    let rowB := univ.filter fun x : Fin 111 => M (.inl (eL0 (.inr b))) x = true
    have hrow : rowB.card = 11 := rows (.inl (eL0 (.inr b)))
    let inS := S.filter fun x => M (.inl (eL0 (.inr b))) x = true
    have hinS : inS.card = 4 := heavyS (eL0 (.inr b))
    let dblsB : Finset (Fin 111) := (univ.filter fun e : Q => b = e.1.1 ∨ b = e.1.2).image dbl
    have hdbls_card : dblsB.card = 3 := by
      rw [card_image_of_injective _ dbl_inj]
      have h3 : ∀ b : Fin 4, (univ.filter fun e : {e : Fin 4 × Fin 4 // e.1 < e.2} => b = e.1.1 ∨ b = e.1.2).card = 3 := by decide
      exact h3 b
    have hpart : rowB = inS ∪ (dblsB ∪ privV b) := by
      ext x
      simp only [rowB, inS, dblsB, privV, mem_union, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hon
        by_cases hxS : x ∈ S
        · exact Or.inl ⟨hxS, hon⟩
        · right
          rcases ext_class x hxS with rfl | ⟨e, rfl⟩ | ⟨a', ha'⟩ | ⟨b', hb'⟩ | h0
          · exact False.elim (eL0_inr_not_mem b ((on_p_iff _).mp hon))
          · left
            have hmem : (.inr b : L) ∈ Hsup (dbl e) := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [dbl_Hsup e] at hmem
            simp only [mem_insert, mem_singleton, Sum.inr.injEq] at hmem
            exact ⟨e, hmem, rfl⟩
          · have hmem : (.inr b : L) ∈ Hsup x := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [ha', mem_singleton] at hmem; cases hmem
          · have hmem : (.inr b : L) ∈ Hsup x := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [hb', mem_singleton] at hmem
            have : b = b' := Sum.inr.inj hmem
            subst this; exact Or.inr ⟨hxS, hb'⟩
          · have hmem : (.inr b : L) ∈ Hsup x := mem_filter.mpr ⟨mem_univ _, hon⟩
            rw [h0] at hmem; simp at hmem
      · rintro (⟨_, hon⟩ | ⟨e, he, rfl⟩ | ⟨_, hb⟩)
        · exact hon
        · rcases he with rfl | rfl
          · exact (dbl_on e).1
          · exact (dbl_on e).2
        · have : (.inr b : L) ∈ Hsup x := hb ▸ mem_singleton_self _
          exact (mem_filter.mp this).2
    have hd1 : Disjoint inS (dblsB ∪ privV b) := by
      rw [disjoint_left]
      intro x hx1 hx2
      have hxS : x ∈ S := (mem_filter.mp hx1).1
      rcases mem_union.mp hx2 with hd | hpr
      · obtain ⟨e, _, rfl⟩ := mem_image.mp hd
        exact dbl_out e hxS
      · exact (mem_filter.mp hpr).2.1 hxS
    have hd2 : Disjoint dblsB (privV b) := by
      rw [disjoint_left]
      intro x hx1 hx2
      obtain ⟨e, _, rfl⟩ := mem_image.mp hx1
      have hcard := congrArg Finset.card ((dbl_Hsup e).symm.trans (mem_filter.mp hx2).2.2)
      rw [card_pair (fun h => ne_of_lt e.2 (Sum.inr.inj h)), card_singleton] at hcard
      omega
    rw [hpart, card_union_of_disjoint hd1, card_union_of_disjoint hd2, hinS, hdbls_card] at hrow
    omega
  -- Card of zeros = 48
  have card_zeros : zeros.card = 48 := by
    let allH : Finset (Fin 111) := univ.biUnion privH
    let allV : Finset (Fin 111) := univ.biUnion privV
    let allD : Finset (Fin 111) := univ.image dbl
    have hallD : allD.card = 6 := by
      rw [card_image_of_injective _ dbl_inj, card_univ, card_Q]
    have hallH : allH.card = 24 := by
      rw [card_biUnion]
      · simp [card_privH]
      · intro a1 _ a2 _ hne
        rw [Function.onFun, disjoint_left]
        intro x h1 h2
        have eq := (mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2
        have : (Sum.inl a1 : L) ∈ ({.inl a2} : Finset L) := eq ▸ mem_singleton_self _
        exact hne (Sum.inl.inj (mem_singleton.mp this))
    have hallV : allV.card = 16 := by
      rw [card_biUnion]
      · simp [card_privV]
      · intro b1 _ b2 _ hne
        rw [Function.onFun, disjoint_left]
        intro x h1 h2
        have eq := (mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2
        have : (Sum.inr b1 : L) ∈ ({.inr b2} : Finset L) := eq ▸ mem_singleton_self _
        exact hne (Sum.inr.inj (mem_singleton.mp this))
    have hcov : (univ : Finset (Fin 111)) = S ∪ ({p} ∪ (allD ∪ (allH ∪ (allV ∪ zeros)))) := by
      ext x
      simp only [mem_univ, mem_union, mem_singleton, allD, allH, allV, privH, privV, zeros,
        mem_image, mem_biUnion, mem_filter, true_and, true_iff]
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · right
        rcases ext_class x hxS with rfl | ⟨e, rfl⟩ | ⟨a, ha⟩ | ⟨b, hb⟩ | h0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨e, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, hxS, ha⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hxS, hb⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxS, h0⟩)))
    have hcard_Hsup_p : (Hsup p).card = 4 := by rw [Hsup_card]; exact cardC
    have hcard_Hsup_d (e : Q) : (Hsup (dbl e)).card = 2 := by
      rw [dbl_Hsup, card_pair (fun h => ne_of_lt e.2 (Sum.inr.inj h))]
    have hd_allV_z : Disjoint allV zeros := by
      rw [disjoint_left]; intro x h1 h2
      obtain ⟨b, _, hb⟩ := mem_biUnion.mp h1
      have eq := (mem_filter.mp hb).2.2.symm.trans (mem_filter.mp h2).2.2
      exact singleton_ne_empty _ eq
    have hd_allH_Vz : Disjoint allH (allV ∪ zeros) := by
      rw [disjoint_left]; intro x h1 h2
      obtain ⟨a, _, ha⟩ := mem_biUnion.mp h1
      rcases mem_union.mp h2 with hv | hz
      · obtain ⟨b, _, hb⟩ := mem_biUnion.mp hv
        have eq := (mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2
        have : (Sum.inl a : L) ∈ ({.inr b} : Finset L) := eq ▸ mem_singleton_self _
        cases mem_singleton.mp this
      · exact singleton_ne_empty _ ((mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hz).2.2)
    have hd_allD_HVz : Disjoint allD (allH ∪ (allV ∪ zeros)) := by
      rw [disjoint_left]; intro x h1 h2
      obtain ⟨e, _, rfl⟩ := mem_image.mp h1
      have hc2 := hcard_Hsup_d e
      rcases mem_union.mp h2 with hh | h2'
      · obtain ⟨a, _, ha⟩ := mem_biUnion.mp hh
        rw [(mem_filter.mp ha).2.2, card_singleton] at hc2; omega
      · rcases mem_union.mp h2' with hv | hz
        · obtain ⟨b, _, hb⟩ := mem_biUnion.mp hv
          rw [(mem_filter.mp hb).2.2, card_singleton] at hc2; omega
        · rw [(mem_filter.mp hz).2.2, card_empty] at hc2; omega
    have hd_p_DHVz : Disjoint ({p} : Finset (Fin 111)) (allD ∪ (allH ∪ (allV ∪ zeros))) := by
      rw [disjoint_singleton_left]; intro h2
      have hc4 := hcard_Hsup_p
      rcases mem_union.mp h2 with hd | h2'
      · obtain ⟨e, _, he⟩ := mem_image.mp hd
        have := hcard_Hsup_d e; rw [he] at this; omega
      · rcases mem_union.mp h2' with hh | h2''
        · obtain ⟨a, _, ha⟩ := mem_biUnion.mp hh
          rw [(mem_filter.mp ha).2.2, card_singleton] at hc4; omega
        · rcases mem_union.mp h2'' with hv | hz
          · obtain ⟨b, _, hb⟩ := mem_biUnion.mp hv
            rw [(mem_filter.mp hb).2.2, card_singleton] at hc4; omega
          · rw [(mem_filter.mp hz).2.2, card_empty] at hc4; omega
    have hd_S_rest : Disjoint S ({p} ∪ (allD ∪ (allH ∪ (allV ∪ zeros)))) := by
      rw [disjoint_left]; intro x hxS h2
      rcases mem_union.mp h2 with hp' | h2'
      · exact hp (mem_singleton.mp hp' ▸ hxS)
      · rcases mem_union.mp h2' with hd | h2''
        · obtain ⟨e, _, rfl⟩ := mem_image.mp hd; exact dbl_out e hxS
        · rcases mem_union.mp h2'' with hh | h2'''
          · obtain ⟨a, _, ha⟩ := mem_biUnion.mp hh; exact (mem_filter.mp ha).2.1 hxS
          · rcases mem_union.mp h2''' with hv | hz
            · obtain ⟨b, _, hb⟩ := mem_biUnion.mp hv; exact (mem_filter.mp hb).2.1 hxS
            · exact (mem_filter.mp hz).2.1 hxS
    have htot := congrArg Finset.card hcov
    rw [card_univ, Fintype.card_fin,
        card_union_of_disjoint hd_S_rest,
        card_union_of_disjoint hd_p_DHVz,
        card_union_of_disjoint hd_allD_HVz,
        card_union_of_disjoint hd_allH_Vz,
        card_union_of_disjoint hd_allV_z,
        cardS, card_singleton, hallD, hallH, hallV] at htot
    omega
  -- Now analyze the 4 two-secants through q23 = dbl ⟨(2, 3), by decide⟩
  let q23 : Fin 111 := dbl ⟨(2, 3), by decide⟩
  let B23 : Finset (Fin 72) := univ.filter fun b => M (.inr b) q23 = true
  have cardB23 : B23.card = 4 := by
    have hA : (univ.filter fun a : Fin 8 => M (.inl a) q23 = true).card = 2 := by
      rw [← Hsup_card, dbl_Hsup]
      exact card_pair (by decide)
    have hout := outside q23 (dbl_out _)
    change 2 * (univ.filter fun a : Fin 8 => M (.inl a) q23 = true).card + B23.card = 8 at hout
    omega
  have secant_endpoints (b : Fin 72) (hb : b ∈ B23) :
      ∃ a0 a1 : Fin 4, a0 ≠ a1 ∧
        M (.inr b) (grid (a0, 0)).1 = true ∧ M (.inr b) (grid (a1, 1)).1 = true := by
    have hbq : M (.inr b) q23 = true := (mem_filter.mp hb).2
    let onB := S.filter fun x => M (.inr b) x = true
    have honB : onB.card = 2 := lightS b
    obtain ⟨x, y, hxy, hpair⟩ := card_eq_two.mp honB
    have hx : x ∈ onB := hpair ▸ mem_insert_self _ _
    have hy : y ∈ onB := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨hxS, hbx⟩ := mem_filter.mp hx
    obtain ⟨hyS, hby⟩ := mem_filter.mp hy
    let ab1 := grid.symm ⟨x, hxS⟩
    let ab2 := grid.symm ⟨y, hyS⟩
    have hgx : (grid ab1).1 = x := congrArg Subtype.val (grid.apply_symm_apply ⟨x, hxS⟩)
    have hgy : (grid ab2).1 = y := congrArg Subtype.val (grid.apply_symm_apply ⟨y, hyS⟩)
    have hcol_lt (ab : Fin 4 × Fin 4) (hmb : M (.inr b) (grid ab).1 = true) : ab.2 = 0 ∨ ab.2 = 1 := by
      rcases ab with ⟨ar, ac⟩
      dsimp only
      fin_cases ac
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hv : M (.inl (eL0 (.inr 2))) (grid (ar, 2)).1 = true := by
          simpa using grid_heavy_V 2 2 ar
        have heq := row_unique (.inl (eL0 (.inr 2))) (.inr b) (by simp) (grid (ar, 2)).1 q23
          ⟨hv, hmb⟩ ⟨(dbl_on ⟨(2, 3), by decide⟩).1, hbq⟩
        exact False.elim (dbl_out ⟨(2, 3), by decide⟩ (heq ▸ (grid (ar, 2)).2))
      · have hv : M (.inl (eL0 (.inr 3))) (grid (ar, 3)).1 = true := by
          simpa using grid_heavy_V 3 3 ar
        have heq := row_unique (.inl (eL0 (.inr 3))) (.inr b) (by simp) (grid (ar, 3)).1 q23
          ⟨hv, hmb⟩ ⟨(dbl_on ⟨(2, 3), by decide⟩).2, hbq⟩
        exact False.elim (dbl_out ⟨(2, 3), by decide⟩ (heq ▸ (grid (ar, 3)).2))
    have hcol_ne : ab1.2 ≠ ab2.2 := by
      intro heqc
      have hv1 : M (.inl (eL0 (.inr ab1.2))) x = true := by
        rw [← hgx]; simpa using grid_heavy_V ab1.2 ab1.2 ab1.1
      have hv2 : M (.inl (eL0 (.inr ab1.2))) y = true := by
        rw [← hgy, heqc]; simpa using grid_heavy_V ab2.2 ab2.2 ab2.1
      have := colPairs x y hxy (.inl (eL0 (.inr ab1.2))) (.inr b) hv1 hv2 hbx hby
      cases this
    have hrow_ne : ab1.1 ≠ ab2.1 := by
      intro heqr
      have hh1 : M (.inl (eL0 (.inl ab1.1))) x = true := by
        rw [← hgx]; simpa using grid_heavy_H ab1.1 ab1.1 ab1.2
      have hh2 : M (.inl (eL0 (.inl ab1.1))) y = true := by
        rw [← hgy, heqr]; simpa using grid_heavy_H ab2.1 ab2.1 ab2.2
      have := colPairs x y hxy (.inl (eL0 (.inl ab1.1))) (.inr b) hh1 hh2 hbx hby
      cases this
    rcases hcol_lt ab1 (hgx.symm ▸ hbx) with hc1 | hc1 <;>
    rcases hcol_lt ab2 (hgy.symm ▸ hby) with hc2 | hc2
    · exact False.elim (hcol_ne (hc1.trans hc2.symm))
    · exact ⟨ab1.1, ab2.1, hrow_ne, by rw [← hc1, hgx]; exact hbx, by rw [← hc2, hgy]; exact hby⟩
    · exact ⟨ab2.1, ab1.1, hrow_ne.symm, by rw [← hc2, hgy]; exact hby, by rw [← hc1, hgx]; exact hbx⟩
    · exact False.elim (hcol_ne (hc1.trans hc2.symm))
  -- Build bijection fB : Fin 4 ≃ ↥B23 and derangement σ : Equiv.Perm (Fin 4)
  let a0Of (b : ↥B23) : Fin 4 := Classical.choose (secant_endpoints b.1 b.2)
  let a1Of (b : ↥B23) : Fin 4 := Classical.choose (Classical.choose_spec (secant_endpoints b.1 b.2))
  have aOf_spec (b : ↥B23) :
      a0Of b ≠ a1Of b ∧
      M (.inr b.1) (grid (a0Of b, 0)).1 = true ∧
      M (.inr b.1) (grid (a1Of b, 1)).1 = true :=
    Classical.choose_spec (Classical.choose_spec (secant_endpoints b.1 b.2))
  have a0_inj : Function.Injective a0Of := by
    intro b1 b2 heq
    apply Subtype.ext
    by_contra hne
    have hpt := row_unique (.inr b1.1) (.inr b2.1) (fun h => hne (Sum.inr.inj h))
      (grid (a0Of b1, 0)).1 q23
      ⟨(aOf_spec b1).2.1, heq ▸ (aOf_spec b2).2.1⟩
      ⟨(mem_filter.mp b1.2).2, (mem_filter.mp b2.2).2⟩
    exact dbl_out ⟨(2, 3), by decide⟩ (hpt ▸ (grid (a0Of b1, 0)).2)
  have a1_inj : Function.Injective a1Of := by
    intro b1 b2 heq
    apply Subtype.ext
    by_contra hne
    have hpt := row_unique (.inr b1.1) (.inr b2.1) (fun h => hne (Sum.inr.inj h))
      (grid (a1Of b1, 1)).1 q23
      ⟨(aOf_spec b1).2.2, heq ▸ (aOf_spec b2).2.2⟩
      ⟨(mem_filter.mp b1.2).2, (mem_filter.mp b2.2).2⟩
    exact dbl_out ⟨(2, 3), by decide⟩ (hpt ▸ (grid (a1Of b1, 1)).2)
  let eB23 : ↥B23 ≃ Fin 4 := Equiv.ofBijective a0Of
    ((Fintype.bijective_iff_injective_and_card a0Of).mpr
      ⟨a0_inj, by rw [Fintype.card_coe, cardB23, Fintype.card_fin]⟩)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun a => a1Of (eB23.symm a))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨a1_inj.comp eB23.symm.injective, rfl⟩)
  have hσ_derang : ∀ a : Fin 4, σ a ≠ a := by
    intro a heq
    have h0 : a0Of (eB23.symm a) = a := eB23.apply_symm_apply a
    exact (aOf_spec (eB23.symm a)).1 (h0.trans heq.symm)
  obtain ⟨ρ, hρ⟩ := derangement_conjugacy σ hσ_derang
  -- Build row-permuted line equivalence eL : L ≃ Fin 8, light-line perm eB : Fin 72 ≃ Fin 72, and point equiv eP : P ≃ Fin 111
  let eL : L ≃ Fin 8 := (Equiv.sumCongr ρ.symm (Equiv.refl (Fin 4))).trans eL0
  have card_B23_compl : (univ \ B23).card = 68 := by
    rw [card_sdiff_of_subset (subset_univ B23), card_univ, Fintype.card_fin, cardB23]
  let eRestB : Fin 68 ≃ {b : Fin 72 // b ∈ univ \ B23} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_B23_compl])).symm
  let gB (i : Fin 72) : Fin 72 :=
    if h : i.val < 4 then (eB23.symm (ρ.symm ⟨i.val, h⟩)).1 else (eRestB ⟨i.val - 4, by omega⟩).1
  have gB_inj : Function.Injective gB := by
    intro i j heq
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [gB, dif_pos hi, dif_pos hj] at heq
      have h1 : (⟨i.val, hi⟩ : Fin 4) = ⟨j.val, hj⟩ := ρ.symm.injective (eB23.symm.injective (Subtype.ext heq))
      exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h1)
    · simp only [gB, dif_pos hi, dif_neg hj] at heq
      have h1 := (eB23.symm (ρ.symm ⟨i.val, hi⟩)).2
      have h2 := (mem_sdiff.mp (eRestB ⟨j.val - 4, by omega⟩).2).2
      exact False.elim (h2 (heq ▸ h1))
    · simp only [gB, dif_neg hi, dif_pos hj] at heq
      have h1 := (eB23.symm (ρ.symm ⟨j.val, hj⟩)).2
      have h2 := (mem_sdiff.mp (eRestB ⟨i.val - 4, by omega⟩).2).2
      exact False.elim (h2 (heq.symm ▸ h1))
    · simp only [gB, dif_neg hi, dif_neg hj] at heq
      have h1 := eRestB.injective (Subtype.ext heq)
      have hv := congrArg Fin.val h1
      dsimp only at hv
      exact Fin.ext (by omega)
  let eB : Fin 72 ≃ Fin 72 := Equiv.ofBijective gB
    ((Fintype.bijective_iff_injective_and_card gB).mpr ⟨gB_inj, rfl⟩)
  let eR : L ⊕ Fin 72 ≃ Fin 8 ⊕ Fin 72 := Equiv.sumCongr eL eB
  let ePrivH (a : Fin 4) : Fin 6 ≃ {x : Fin 111 // x ∈ privH (ρ.symm a)} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype] using card_privH (ρ.symm a))).symm
  let ePrivV (b : Fin 4) : Fin 4 ≃ {x : Fin 111 // x ∈ privV b} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype] using card_privV b)).symm
  let eZeros : Fin 48 ≃ {x : Fin 111 // x ∈ zeros} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype] using card_zeros)).symm
  let fP : P → Fin 111
    | .inl (.inl (a, b)) => (grid (ρ.symm a, b)).1
    | .inl (.inr (.inl ())) => p
    | .inl (.inr (.inr (.inl e))) => dbl e
    | .inl (.inr (.inr (.inr (.inl (a, i))))) => (ePrivH a i).1
    | .inl (.inr (.inr (.inr (.inr (b, i))))) => (ePrivV b i).1
    | .inr k => (eZeros k).1
  have fP_inS : ∀ x : P, fP x ∈ S ↔ ∃ a b : Fin 4, x = .inl (.inl (a, b)) := by
    intro x
    rcases x with (⟨a, b⟩ | ⟨⟨⟩ | ⟨e | (⟨a, i⟩ | ⟨b, i⟩)⟩⟩) | k
    · exact ⟨fun _ => ⟨a, b, rfl⟩, fun _ => (grid (ρ.symm a, b)).2⟩
    · exact ⟨fun h => absurd h hp, by rintro ⟨_, _, h⟩; cases h⟩
    · exact ⟨fun h => absurd h (dbl_out e), by rintro ⟨_, _, h⟩; cases h⟩
    · exact ⟨fun h => absurd h (mem_filter.mp (ePrivH a i).2).2.1, by rintro ⟨_, _, h⟩; cases h⟩
    · exact ⟨fun h => absurd h (mem_filter.mp (ePrivV b i).2).2.1, by rintro ⟨_, _, h⟩; cases h⟩
    · exact ⟨fun h => absurd h (mem_filter.mp (eZeros k).2).2.1, by rintro ⟨_, _, h⟩; cases h⟩
  have fP_inj : Function.Injective fP := by
    intro x y heq
    have hcard_p : (Hsup p).card = 4 := by rw [Hsup_card]; exact cardC
    have hcard_d (e : Q) : (Hsup (dbl e)).card = 2 := by
      rw [dbl_Hsup, card_pair (fun h => ne_of_lt e.2 (Sum.inr.inj h))]
    rcases x with (⟨a1, b1⟩ | ⟨⟨⟩ | ⟨e1 | (⟨a1, i1⟩ | ⟨b1, i1⟩)⟩⟩) | k1 <;>
    rcases y with (⟨a2, b2⟩ | ⟨⟨⟩ | ⟨e2 | (⟨a2, i2⟩ | ⟨b2, i2⟩)⟩⟩) | k2 <;>
    dsimp only [fP] at heq
    · have := grid.injective (Subtype.ext heq)
      have ha : a1 = a2 := ρ.symm.injective (congrArg Prod.fst this)
      have hb : b1 = b2 := congrArg Prod.snd this
      rw [ha, hb]
    · exact False.elim (hp (heq ▸ (grid (ρ.symm a1, b1)).2))
    · exact False.elim (dbl_out e2 (heq ▸ (grid (ρ.symm a1, b1)).2))
    · exact False.elim ((mem_filter.mp (ePrivH a2 i2).2).2.1 (heq ▸ (grid (ρ.symm a1, b1)).2))
    · exact False.elim ((mem_filter.mp (ePrivV b2 i2).2).2.1 (heq ▸ (grid (ρ.symm a1, b1)).2))
    · exact False.elim ((mem_filter.mp (eZeros k2).2).2.1 (heq ▸ (grid (ρ.symm a1, b1)).2))
    · exact False.elim (hp (heq.symm ▸ (grid (ρ.symm a2, b2)).2))
    · rfl
    · exact False.elim (dbl_ne_p e2 heq.symm)
    · have h := (mem_filter.mp (ePrivH a2 i2).2).2.2; rw [← heq] at h
      have hc := congrArg Finset.card h; rw [hcard_p, card_singleton] at hc; omega
    · have h := (mem_filter.mp (ePrivV b2 i2).2).2.2; rw [← heq] at h
      have hc := congrArg Finset.card h; rw [hcard_p, card_singleton] at hc; omega
    · have h := (mem_filter.mp (eZeros k2).2).2.2; rw [← heq] at h
      have hc := congrArg Finset.card h; rw [hcard_p, card_empty] at hc; omega
    · exact False.elim (dbl_out e1 (heq.symm ▸ (grid (ρ.symm a2, b2)).2))
    · exact False.elim (dbl_ne_p e1 heq)
    · rw [dbl_inj heq]
    · have h := (mem_filter.mp (ePrivH a2 i2).2).2.2; rw [← heq] at h
      have hc := congrArg Finset.card h; rw [hcard_d e1, card_singleton] at hc; omega
    · have h := (mem_filter.mp (ePrivV b2 i2).2).2.2; rw [← heq] at h
      have hc := congrArg Finset.card h; rw [hcard_d e1, card_singleton] at hc; omega
    · have h := (mem_filter.mp (eZeros k2).2).2.2; rw [← heq] at h
      have hc := congrArg Finset.card h; rw [hcard_d e1, card_empty] at hc; omega
    · exact False.elim ((mem_filter.mp (ePrivH a1 i1).2).2.1 (heq.symm ▸ (grid (ρ.symm a2, b2)).2))
    · have h := (mem_filter.mp (ePrivH a1 i1).2).2.2; rw [heq] at h
      have hc := congrArg Finset.card h; rw [hcard_p, card_singleton] at hc; omega
    · have h := (mem_filter.mp (ePrivH a1 i1).2).2.2; rw [heq] at h
      have hc := congrArg Finset.card h; rw [hcard_d e2, card_singleton] at hc; omega
    · have h1 := (mem_filter.mp (ePrivH a1 i1).2).2.2
      have h2 := (mem_filter.mp (ePrivH a2 i2).2).2.2
      rw [heq] at h1
      have ha : a1 = a2 := ρ.symm.injective (Sum.inl.inj (singleton_injective (h1.symm.trans h2)))
      subst ha
      have hi : i1 = i2 := (ePrivH a1).injective (Subtype.ext heq)
      rw [hi]
    · have h1 := (mem_filter.mp (ePrivH a1 i1).2).2.2
      have h2 := (mem_filter.mp (ePrivV b2 i2).2).2.2
      rw [heq] at h1
      cases singleton_injective (h1.symm.trans h2)
    · have h1 := (mem_filter.mp (ePrivH a1 i1).2).2.2
      have h2 := (mem_filter.mp (eZeros k2).2).2.2
      rw [heq] at h1
      exact False.elim (singleton_ne_empty _ (h1.symm.trans h2))
    · exact False.elim ((mem_filter.mp (ePrivV b1 i1).2).2.1 (heq.symm ▸ (grid (ρ.symm a2, b2)).2))
    · have h := (mem_filter.mp (ePrivV b1 i1).2).2.2; rw [heq] at h
      have hc := congrArg Finset.card h; rw [hcard_p, card_singleton] at hc; omega
    · have h := (mem_filter.mp (ePrivV b1 i1).2).2.2; rw [heq] at h
      have hc := congrArg Finset.card h; rw [hcard_d e2, card_singleton] at hc; omega
    · have h1 := (mem_filter.mp (ePrivV b1 i1).2).2.2
      have h2 := (mem_filter.mp (ePrivH a2 i2).2).2.2
      rw [heq] at h1
      cases singleton_injective (h1.symm.trans h2)
    · have h1 := (mem_filter.mp (ePrivV b1 i1).2).2.2
      have h2 := (mem_filter.mp (ePrivV b2 i2).2).2.2
      rw [heq] at h1
      have hb : b1 = b2 := Sum.inr.inj (singleton_injective (h1.symm.trans h2))
      subst hb
      have hi : i1 = i2 := (ePrivV b1).injective (Subtype.ext heq)
      rw [hi]
    · have h1 := (mem_filter.mp (ePrivV b1 i1).2).2.2
      have h2 := (mem_filter.mp (eZeros k2).2).2.2
      rw [heq] at h1
      exact False.elim (singleton_ne_empty _ (h1.symm.trans h2))
    · exact False.elim ((mem_filter.mp (eZeros k1).2).2.1 (heq.symm ▸ (grid (ρ.symm a2, b2)).2))
    · have h := (mem_filter.mp (eZeros k1).2).2.2; rw [heq] at h
      have hc := congrArg Finset.card h; rw [hcard_p, card_empty] at hc; omega
    · have h := (mem_filter.mp (eZeros k1).2).2.2; rw [heq] at h
      have hc := congrArg Finset.card h; rw [hcard_d e2, card_empty] at hc; omega
    · have h1 := (mem_filter.mp (eZeros k1).2).2.2
      have h2 := (mem_filter.mp (ePrivH a2 i2).2).2.2
      rw [heq] at h1
      exact False.elim (singleton_ne_empty _ (h2.symm.trans h1))
    · have h1 := (mem_filter.mp (eZeros k1).2).2.2
      have h2 := (mem_filter.mp (ePrivV b2 i2).2).2.2
      rw [heq] at h1
      exact False.elim (singleton_ne_empty _ (h2.symm.trans h1))
    · rw [eZeros.injective (Subtype.ext heq)]
  have cardP : Fintype.card P = Fintype.card (Fin 111) := by
    simp only [P, Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, card_Q]
  let eP : P ≃ Fin 111 := Equiv.ofBijective fP
    ((Fintype.bijective_iff_injective_and_card fP).mpr ⟨fP_inj, cardP⟩)
  let N (l : L ⊕ Fin 72) (x : P) : Bool := M (eR l) (eP x)
  let U : Finset P := univ.filter fun x => ∃ a b : Fin 4, x = .inl (.inl (a, b))
  have mem_U_iff (x : P) : x ∈ U ↔ eP x ∈ S := by
    simp only [U, mem_filter, mem_univ, true_and]
    exact (fP_inS x).symm
  have N_rows (l : L ⊕ Fin 72) : (univ.filter fun x => N l x = true).card = 11 :=
    (card_filter_relabel eP (fun y => M (eR l) y = true)).trans (rows (eR l))
  have N_twos (b : Fin 72) : (U.filter fun x => N (.inr b) x = true).card = 2 := by
    have hmap : U.map eP.toEmbedding = S := by
      ext y
      rw [mem_map_equiv]
      simpa using mem_U_iff (eP.symm y)
    have h1 := lightS (eB b)
    rw [← hmap, filter_map, card_map] at h1
    exact h1
  have N_A (x : P) :
      (univ.filter fun l : L => N (.inl l) x = true).card =
      (univ.filter fun a : Fin 8 => M (.inl a) (eP x) = true).card :=
    card_filter_relabel eL (fun a => M (.inl a) (eP x) = true)
  have N_B (x : P) :
      (univ.filter fun b : Fin 72 => N (.inr b) x = true).card =
      (univ.filter fun b : Fin 72 => M (.inr b) (eP x) = true).card :=
    card_filter_relabel eB (fun b => M (.inr b) (eP x) = true)
  have N_in (x : P) (hx : x ∈ U) :
      (univ.filter fun l : L => N (.inl l) x = true).card = 2 ∧
      (univ.filter fun b : Fin 72 => N (.inr b) x = true).card = 9 := by
    rw [N_A, N_B]; exact inside (eP x) ((mem_U_iff x).mp hx)
  have N_out (x : P) (hx : x ∉ U) :
      2 * (univ.filter fun l : L => N (.inl l) x = true).card +
      (univ.filter fun b : Fin 72 => N (.inr b) x = true).card = 8 := by
    rw [N_A, N_B]; exact outside (eP x) (fun h => hx ((mem_U_iff x).mpr h))
  have N_rowPairs (l m : L ⊕ Fin 72) (hne : l ≠ m) :
      ∃! x, N l x = true ∧ N m x = true :=
    unique_relabel eP _ (rowPairs (eR l) (eR m) (fun h => hne (eR.injective h)))
  have N_colPairs (x y : P) (hne : x ≠ y) (l m : L ⊕ Fin 72)
      (hlx : N l x = true) (hly : N l y = true) (hmx : N m x = true) (hmy : N m y = true) : l = m :=
    eR.injective (colPairs (eP x) (eP y) (fun h => hne (eP.injective h)) (eR l) (eR m) hlx hly hmx hmy)
  have N_gridH (a b j : Fin 4) : N (.inl (.inl a)) (.inl (.inl (b, j))) = decide (a = b) := by
    change M (.inl (eL0 (.inl (ρ.symm a)))) (grid (ρ.symm b, j)).1 = decide (a = b)
    rw [grid_heavy_H]
    exact Bool.eq_iff_iff.mpr (by simp [ρ.symm.injective.eq_iff])
  have N_gridV (a b j : Fin 4) : N (.inl (.inr a)) (.inl (.inl (j, b))) = decide (a = b) := by
    change M (.inl (eL0 (.inr a))) (grid (ρ.symm j, b)).1 = decide (a = b)
    exact grid_heavy_V a b (ρ.symm j)
  have N_quad (a : Fin 4) :
      N (.inl (.inl a)) (.inl (.inr (.inl ()))) = true ∧
      N (.inl (.inr a)) (.inl (.inr (.inl ()))) = false := by
    constructor
    · change M (.inl (eL0 (.inl (ρ.symm a)))) p = true
      exact (on_p_iff _).mpr (eL0_inl_mem (ρ.symm a))
    · change M (.inl (eL0 (.inr a))) p = false
      cases hv : M (.inl (eL0 (.inr a))) p with
      | false => rfl
      | true => exact False.elim (eL0_inr_not_mem a ((on_p_iff _).mp hv))
  have N_dbl (a : Fin 4) (e : Q) :
      N (.inl (.inl a)) (.inl (.inr (.inr (.inl e)))) = false ∧
      N (.inl (.inr a)) (.inl (.inr (.inr (.inl e)))) = decide (a = e.1.1 ∨ a = e.1.2) := by
    constructor
    · change M (.inl (eL0 (.inl (ρ.symm a)))) (dbl e) = false
      cases hv : M (.inl (eL0 (.inl (ρ.symm a)))) (dbl e) with
      | false => rfl
      | true =>
        have hm : (.inl (ρ.symm a) : L) ∈ Hsup (dbl e) := mem_filter.mpr ⟨mem_univ _, hv⟩
        rw [dbl_Hsup e] at hm; simp at hm
    · change M (.inl (eL0 (.inr a))) (dbl e) = decide (a = e.1.1 ∨ a = e.1.2)
      apply Bool.eq_iff_iff.mpr
      have hm : M (.inl (eL0 (.inr a))) (dbl e) = true ↔ (.inr a : L) ∈ Hsup (dbl e) := by simp [Hsup]
      rw [hm, dbl_Hsup e]
      simp
  have N_privH (a b : Fin 4) (i : Fin 6) :
      N (.inl (.inl a)) (.inl (.inr (.inr (.inr (.inl (b, i)))))) = decide (a = b) ∧
      N (.inl (.inr a)) (.inl (.inr (.inr (.inr (.inl (b, i)))))) = false := by
    have hsup := (mem_filter.mp (ePrivH b i).2).2.2
    constructor
    · change M (.inl (eL0 (.inl (ρ.symm a)))) (ePrivH b i).1 = decide (a = b)
      apply Bool.eq_iff_iff.mpr
      have hm : M (.inl (eL0 (.inl (ρ.symm a)))) (ePrivH b i).1 = true ↔
          (.inl (ρ.symm a) : L) ∈ Hsup (ePrivH b i).1 := by simp [Hsup]
      rw [hm, hsup]
      simp [ρ.symm.injective.eq_iff]
    · change M (.inl (eL0 (.inr a))) (ePrivH b i).1 = false
      cases hv : M (.inl (eL0 (.inr a))) (ePrivH b i).1 with
      | false => rfl
      | true =>
        have hm : (.inr a : L) ∈ Hsup (ePrivH b i).1 := mem_filter.mpr ⟨mem_univ _, hv⟩
        rw [hsup] at hm; simp at hm
  have N_privV (a b : Fin 4) (i : Fin 4) :
      N (.inl (.inl a)) (.inl (.inr (.inr (.inr (.inr (b, i)))))) = false ∧
      N (.inl (.inr a)) (.inl (.inr (.inr (.inr (.inr (b, i)))))) = decide (a = b) := by
    have hsup := (mem_filter.mp (ePrivV b i).2).2.2
    constructor
    · change M (.inl (eL0 (.inl (ρ.symm a)))) (ePrivV b i).1 = false
      cases hv : M (.inl (eL0 (.inl (ρ.symm a)))) (ePrivV b i).1 with
      | false => rfl
      | true =>
        have hm : (.inl (ρ.symm a) : L) ∈ Hsup (ePrivV b i).1 := mem_filter.mpr ⟨mem_univ _, hv⟩
        rw [hsup] at hm; simp at hm
    · change M (.inl (eL0 (.inr a))) (ePrivV b i).1 = decide (a = b)
      apply Bool.eq_iff_iff.mpr
      have hm : M (.inl (eL0 (.inr a))) (ePrivV b i).1 = true ↔
          (.inr a : L) ∈ Hsup (ePrivV b i).1 := by simp [Hsup]
      rw [hm, hsup]
      simp
  have N_zero (a : L) (k : Fin 48) : N (.inl a) (.inr k) = false := by
    have hsup := (mem_filter.mp (eZeros k).2).2.2
    cases hv : N (.inl a) (.inr k) with
    | false => rfl
    | true =>
      have hm : (Equiv.sumCongr ρ.symm (Equiv.refl (Fin 4)) a) ∈ Hsup (eZeros k).1 :=
        mem_filter.mpr ⟨mem_univ _, hv⟩
      rw [hsup] at hm; simp at hm
  have N_secant (a : Fin 4) :
      N (.inr ⟨a.val, by omega⟩) (.inl (.inr (.inr (.inl ⟨(2, 3), by decide⟩)))) = true ∧
      N (.inr ⟨a.val, by omega⟩) (.inl (.inl (a, 0))) = true ∧
      N (.inr ⟨a.val, by omega⟩) (.inl (.inl (ρ (σ (ρ.symm a)), 1))) = true := by
    have heB : eB ⟨a.val, by omega⟩ = (eB23.symm (ρ.symm a)).1 := by
      change gB ⟨a.val, by omega⟩ = _
      simp [gB, a.isLt]
    refine ⟨?_, ?_, ?_⟩
    · change M (.inr (eB ⟨a.val, by omega⟩)) q23 = true
      rw [heB]
      exact (mem_filter.mp (eB23.symm (ρ.symm a)).2).2
    · change M (.inr (eB ⟨a.val, by omega⟩)) (grid (ρ.symm a, 0)).1 = true
      rw [heB]
      have h0 : a0Of (eB23.symm (ρ.symm a)) = ρ.symm a := eB23.apply_symm_apply _
      simpa [h0] using (aOf_spec (eB23.symm (ρ.symm a))).2.1
    · change M (.inr (eB ⟨a.val, by omega⟩)) (grid (ρ.symm (ρ (σ (ρ.symm a))), 1)).1 = true
      rw [heB, ρ.symm_apply_apply]
      exact (aOf_spec (eB23.symm (ρ.symm a))).2.2
  rcases hρ with h1 | h2
  · apply hCycle
    refine ⟨N, N_rows, N_twos, N_in, N_out, N_rowPairs, N_colPairs,
      N_gridH, N_gridV, N_quad, N_dbl, N_privH, N_privV, N_zero, ?_⟩
    intro a
    obtain ⟨hq, h0, h1'⟩ := N_secant a
    rw [h1 a] at h1'
    exact ⟨hq, h0, h1'⟩
  · apply hInvol
    refine ⟨N, N_rows, N_twos, N_in, N_out, N_rowPairs, N_colPairs,
      N_gridH, N_gridV, N_quad, N_dbl, N_privH, N_privV, N_zero, ?_⟩
    intro a
    obtain ⟨hq, h0, h1'⟩ := N_secant a
    rw [h2 a] at h1'
    exact ⟨hq, h0, h1'⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
