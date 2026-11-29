import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R2.H2: Turan's bound through Caro-Wei. With d v the number of
-- points of U joined to v in either direction, the degrees sum to at most 2 |B| <= 2 D |U|. Caro-Wei:
-- picking a point v of least degree, keeping it and discarding its neighbors costs at most 1 of the
-- sum of 1 / (d u + 1) over the discarded points, and degrees only drop on the rest, so induction
-- gives an independent set of size at least the sum of 1 / (d v + 1). The tangent line bound
-- 1 / y >= 2 / c - y / c ^ 2 with c = 2 D + 1 turns that sum into at least |U| / (2 D + 1).

namespace OMAStepE101CaroWei

open Finset

variable {V : Type} [DecidableEq V]

/-- The points of `S` joined to `v` in either direction. -/
def nbhd (S : Finset V) (B : Finset (V × V)) (v : V) : Finset V :=
  S.filter (fun w => (v, w) ∈ B ∨ (w, v) ∈ B)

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

theorem caro_wei (B : Finset (V × V)) : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x, y) ∉ B) ∧
      ∑ v ∈ S, (1 : ℝ) / (((nbhd S B v).card : ℝ) + 1) ≤ T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with h | hne
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · intro x hx
        simp at hx
      · simp [h]
    · obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun u => (nbhd S B u).card) hne
      have hNS : insert v (nbhd S B v) ⊆ S := insert_subset hv (filter_subset _ _)
      have hlt : (S \ insert v (nbhd S B v)).card < n := by
        rw [← hS]
        apply card_lt_card
        refine ⟨sdiff_subset, fun h => ?_⟩
        have h' := h hv
        rw [mem_sdiff] at h'
        exact h'.2 (mem_insert_self _ _)
      obtain ⟨T', hT'S, hT'ind, hT'sum⟩ := ih _ hlt _ rfl
      have hvT' : v ∉ T' := fun h => (mem_sdiff.mp (hT'S h)).2 (mem_insert_self _ _)
      have hfar : ∀ w ∈ T', (v, w) ∉ B ∧ (w, v) ∉ B := by
        intro w hw
        have hw' := mem_sdiff.mp (hT'S hw)
        constructor
        · intro hE'
          exact hw'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hw'.1, Or.inl hE'⟩))
        · intro hE'
          exact hw'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hw'.1, Or.inr hE'⟩))
      refine ⟨insert v T', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (mem_sdiff.mp (hT'S hx)).1
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha1
        · rcases mem_insert.mp hb with rfl | hb1
          · exact absurd rfl hab
          · exact (hfar b hb1).1
        · rcases mem_insert.mp hb with rfl | hb1
          · exact (hfar a ha1).2
          · exact hT'ind a ha1 b hb1 hab
      · rw [card_insert_of_notMem hvT', ← sum_sdiff hNS]
        push_cast
        have hpart : ∑ u ∈ insert v (nbhd S B v), (1 : ℝ) / (((nbhd S B u).card : ℝ) + 1) ≤ 1 := by
          calc ∑ u ∈ insert v (nbhd S B v), (1 : ℝ) / (((nbhd S B u).card : ℝ) + 1)
              ≤ ∑ u ∈ insert v (nbhd S B v), (1 : ℝ) / (((nbhd S B v).card : ℝ) + 1) := by
                apply sum_le_sum
                intro u hu
                apply one_div_le_one_div_of_le (by positivity)
                have := hmin u (hNS hu)
                exact_mod_cast Nat.add_le_add_right this 1
            _ = ((insert v (nbhd S B v)).card : ℝ) / (((nbhd S B v).card : ℝ) + 1) := by
                rw [sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ 1 := by
                rw [div_le_one (by positivity)]
                exact_mod_cast card_insert_le v (nbhd S B v)
        have hrest : ∑ u ∈ S \ insert v (nbhd S B v), (1 : ℝ) / (((nbhd S B u).card : ℝ) + 1) ≤
            ∑ u ∈ S \ insert v (nbhd S B v),
              (1 : ℝ) / (((nbhd (S \ insert v (nbhd S B v)) B u).card : ℝ) + 1) := by
          apply sum_le_sum
          intro u _
          apply one_div_le_one_div_of_le (by positivity)
          have : (nbhd (S \ insert v (nbhd S B v)) B u).card ≤ (nbhd S B u).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          exact_mod_cast Nat.add_le_add_right this 1
        linarith

theorem tangent (y c : ℝ) (hy : 0 < y) (hc : 0 < c) : 2 / c - y / c ^ 2 ≤ 1 / y := by
  have hy' : y ≠ 0 := hy.ne'
  have hc' : c ≠ 0 := hc.ne'
  have e : 1 / y - (2 / c - y / c ^ 2) = (y - c) ^ 2 / (y * c ^ 2) := by
    field_simp
    ring
  have h : 0 ≤ (y - c) ^ 2 / (y * c ^ 2) := by positivity
  linarith

theorem turan (U : Finset V) (B : Finset (V × V)) (D : ℕ) (hB : B.card ≤ D * U.card) :
    ∃ T : Finset V, T ⊆ U ∧ U.card ≤ (2 * D + 1) * T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x, y) ∉ B := by
  obtain ⟨T, hTU, hind, hsum⟩ := caro_wei B U.card U rfl
  refine ⟨T, hTU, ?_, hind⟩
  have hdegN : ∑ v ∈ U, (nbhd U B v).card ≤ 2 * D * U.card := by
    have := deg_sum U B
    nlinarith
  have hdeg : ∑ v ∈ U, ((nbhd U B v).card : ℝ) ≤ 2 * D * U.card := by
    exact_mod_cast hdegN
  have hc : (0 : ℝ) < 2 * D + 1 := by positivity
  have htan : ∀ v ∈ U, 2 / (2 * (D : ℝ) + 1) - (((nbhd U B v).card : ℝ) + 1) / (2 * (D : ℝ) + 1) ^ 2
      ≤ 1 / (((nbhd U B v).card : ℝ) + 1) := fun v _ => tangent _ _ (by positivity) hc
  have h1 := sum_le_sum htan
  rw [sum_sub_distrib, sum_const, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one] at h1
  have h2 : (U.card : ℝ) / (2 * D + 1) ≤ T.card := by
    have h3 : (U.card : ℝ) / (2 * D + 1) ≤
        U.card * (2 / (2 * D + 1)) -
          ((∑ v ∈ U, ((nbhd U B v).card : ℝ)) + U.card) / (2 * D + 1) ^ 2 := by
      have h4 : ((∑ v ∈ U, ((nbhd U B v).card : ℝ)) + U.card) / (2 * D + 1) ^ 2 ≤
          ((2 * D * U.card : ℝ) + U.card) / (2 * D + 1) ^ 2 := by
        gcongr
      have e : (U.card : ℝ) * (2 / (2 * D + 1)) - ((2 * D * U.card : ℝ) + U.card) / (2 * D + 1) ^ 2 =
          (U.card : ℝ) / (2 * D + 1) := by
        field_simp
        ring
      linarith
    linarith
  rw [div_le_iff₀ hc] at h2
  have h5 : (U.card : ℝ) ≤ ((2 * D + 1) * T.card : ℕ) := by
    push_cast
    linarith
  exact_mod_cast h5

end OMAStepE101CaroWei

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2.H2 := by
  intro V U B D hB
  classical
  exact OMAStepE101CaroWei.turan U B D hB
