import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R6.H2.R1.H2: a set T with at most C |T| forbidden ordered pairs has
-- an independent subset of size at least |T| / (2 (4 C + 1)). The degrees of the points of T (the
-- number of points of T joined to them in either direction) sum to at most 2 |E| <= 2 C |T|, so at
-- most half of the points have degree above 4 C. Among the low-degree points, picking any point and
-- discarding it with its at most 4 C neighbors, then recursing, gives an independent set U with
-- (4 C + 1) |U| at least the number of low-degree points.

namespace OMAStepE101Turan

open Finset

variable {V : Type} [DecidableEq V]

def nbhd (T : Finset V) (E : Finset (V × V)) (v : V) : Finset V :=
  T.filter (fun w => (v, w) ∈ E ∨ (w, v) ∈ E)

theorem fiber_sum (T : Finset V) (E : Finset (V × V)) (g : V × V → V) :
    ∑ v ∈ T, (E.filter (fun e => g e = v)).card ≤ E.card := by
  calc ∑ v ∈ T, (E.filter (fun e => g e = v)).card
      = ∑ v ∈ T, ∑ e ∈ E, if g e = v then 1 else 0 := by
        apply sum_congr rfl
        intro v _
        rw [card_filter]
    _ = ∑ e ∈ E, ∑ v ∈ T, if g e = v then 1 else 0 := sum_comm
    _ ≤ ∑ e ∈ E, 1 := by
        apply sum_le_sum
        intro e _
        rw [sum_ite_eq]
        split_ifs <;> omega
    _ = E.card := by rw [sum_const, smul_eq_mul, mul_one]

theorem deg_le (T : Finset V) (E : Finset (V × V)) (v : V) :
    (nbhd T E v).card ≤
      (E.filter (fun e => e.1 = v)).card + (E.filter (fun e => e.2 = v)).card := by
  calc (nbhd T E v).card
      ≤ ((E.filter (fun e => e.1 = v)).image Prod.snd ∪
          (E.filter (fun e => e.2 = v)).image Prod.fst).card := by
        apply card_le_card
        intro w hw
        rw [nbhd, mem_filter] at hw
        rcases hw.2 with h | h
        · exact mem_union_left _ (mem_image.mpr ⟨(v, w), mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨(w, v), mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
    _ ≤ ((E.filter (fun e => e.1 = v)).image Prod.snd).card +
          ((E.filter (fun e => e.2 = v)).image Prod.fst).card := card_union_le _ _
    _ ≤ (E.filter (fun e => e.1 = v)).card + (E.filter (fun e => e.2 = v)).card :=
        add_le_add card_image_le card_image_le

theorem deg_sum (T : Finset V) (E : Finset (V × V)) :
    ∑ v ∈ T, (nbhd T E v).card ≤ 2 * E.card := by
  calc ∑ v ∈ T, (nbhd T E v).card
      ≤ ∑ v ∈ T, ((E.filter (fun e => e.1 = v)).card + (E.filter (fun e => e.2 = v)).card) :=
        sum_le_sum (fun v _ => deg_le T E v)
    _ = ∑ v ∈ T, (E.filter (fun e => e.1 = v)).card +
          ∑ v ∈ T, (E.filter (fun e => e.2 = v)).card := sum_add_distrib
    _ ≤ E.card + E.card := add_le_add (fiber_sum T E Prod.fst) (fiber_sum T E Prod.snd)
    _ = 2 * E.card := by ring

theorem low_half (C : ℕ) (T : Finset V) (E : Finset (V × V)) (hE : E.card ≤ C * T.card) :
    T.card ≤ 2 * (T.filter (fun v => (nbhd T E v).card ≤ 4 * C)).card := by
  have hhigh : (T.filter (fun v => ¬ (nbhd T E v).card ≤ 4 * C)).card * (4 * C + 1) ≤
      2 * C * T.card := by
    calc (T.filter (fun v => ¬ (nbhd T E v).card ≤ 4 * C)).card * (4 * C + 1)
        = ∑ v ∈ T.filter (fun v => ¬ (nbhd T E v).card ≤ 4 * C), (4 * C + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ T.filter (fun v => ¬ (nbhd T E v).card ≤ 4 * C), (nbhd T E v).card := by
          apply sum_le_sum
          intro v hv
          have := (mem_filter.mp hv).2
          omega
      _ ≤ ∑ v ∈ T, (nbhd T E v).card := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ 2 * E.card := deg_sum T E
      _ ≤ 2 * C * T.card := by nlinarith
  have hsplit := card_filter_add_card_filter_not (s := T) (fun v => (nbhd T E v).card ≤ 4 * C)
  rw [← hsplit] at hhigh
  set a := (T.filter (fun v => (nbhd T E v).card ≤ 4 * C)).card with ha
  set b := (T.filter (fun v => ¬ (nbhd T E v).card ≤ 4 * C)).card with hb
  have h1 : b * (2 * C + 1) ≤ 2 * C * a := by nlinarith
  have h2 : b ≤ a := by
    by_contra h
    have h' : a + 1 ≤ b := by omega
    have := Nat.mul_le_mul_right (2 * C + 1) h'
    nlinarith
  omega

theorem indep (C : ℕ) (T : Finset V) (E : Finset (V × V)) : ∀ n : ℕ, ∀ S : Finset V,
    S ⊆ T.filter (fun v => (nbhd T E v).card ≤ 4 * C) → S.card = n →
    ∃ U ⊆ S, (∀ u ∈ U, ∀ w ∈ U, u ≠ w → (u, w) ∉ E) ∧ S.card ≤ (4 * C + 1) * U.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hn
    rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · intro u hu
        simp at hu
      · simp [h]
    · have hvT := mem_filter.mp (hS hv)
      have hsub : S \ insert v (nbhd T E v) ⊆ T.filter (fun v => (nbhd T E v).card ≤ 4 * C) :=
        sdiff_subset.trans hS
      have hlt : (S \ insert v (nbhd T E v)).card < n := by
        rw [← hn]
        apply card_lt_card
        refine ⟨sdiff_subset, fun h => ?_⟩
        have h' := h hv
        rw [mem_sdiff] at h'
        exact h'.2 (mem_insert_self _ _)
      obtain ⟨U', hU'S, hU'ind, hU'card⟩ := ih _ hlt _ hsub rfl
      have hvU' : v ∉ U' := fun h => (mem_sdiff.mp (hU'S h)).2 (mem_insert_self _ _)
      refine ⟨insert v U', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (mem_sdiff.mp (hU'S hx)).1
      · have hfar : ∀ w ∈ U', (v, w) ∉ E ∧ (w, v) ∉ E := by
          intro w hw
          have hw' := mem_sdiff.mp (hU'S hw)
          have hwT : w ∈ T := (mem_filter.mp (hS hw'.1)).1
          constructor
          · intro hE'
            exact hw'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hwT, Or.inl hE'⟩))
          · intro hE'
            exact hw'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hwT, Or.inr hE'⟩))
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha1
        · rcases mem_insert.mp hb with rfl | hb1
          · exact absurd rfl hab
          · exact (hfar b hb1).1
        · rcases mem_insert.mp hb with rfl | hb1
          · exact (hfar a ha1).2
          · exact hU'ind a ha1 b hb1 hab
      · rw [card_insert_of_notMem hvU']
        have h1 : S.card ≤ (S \ insert v (nbhd T E v)).card + (insert v (nbhd T E v)).card := by
          calc S.card ≤ ((S \ insert v (nbhd T E v)) ∪ insert v (nbhd T E v)).card := by
                apply card_le_card
                intro x hx
                by_cases h : x ∈ insert v (nbhd T E v)
                · exact mem_union_right _ h
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
            _ ≤ _ := card_union_le _ _
        have h2 : (insert v (nbhd T E v)).card ≤ 4 * C + 1 := by
          have h3 := card_insert_le v (nbhd T E v)
          have h4 := hvT.2
          omega
        nlinarith

end OMAStepE101Turan

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1.H2 := by
  intro C
  refine ⟨1 / (2 * (4 * (C : ℝ) + 1)), by positivity, ?_⟩
  intro V T E hE
  classical
  obtain ⟨U, hUS, hUind, hUcard⟩ := OMAStepE101Turan.indep C T E _
    (T.filter (fun v => (OMAStepE101Turan.nbhd T E v).card ≤ 4 * C)) (subset_refl _) rfl
  have hhalf := OMAStepE101Turan.low_half C T E hE
  refine ⟨U, hUS.trans (Finset.filter_subset _ _), ?_, hUind⟩
  have hfin : T.card ≤ U.card * (2 * (4 * C + 1)) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact_mod_cast hfin
