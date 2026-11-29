import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2_H3_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R2.H3.R1
-- Credit: @sarrazola
-- H2 is the parent step Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R2.H3 with one extra premise (the consequence of Melchior
-- inequality, five or more points give at most as many four-point lines as two-point lines). The parent
-- step is already proved on main (proofs/Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R2.H3.lean, by @Jwolf52); its proof is
-- reproduced verbatim below with the final theorem renamed to OMAAncestorStep.parent_solution, and H2 drops the
-- extra premise and applies it.


-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R2.H3
-- Credit: @Jwolf52

/-!
Elementary incidence bound on plane curves. Cells are products of short arcs of the curve. Seen
from a fixed point, each arc is an interval of slopes and every slope meets at most `d` arcs, so
only linearly many pairs of arcs are joined through that point. This is the cell-crossing bound,
and Cauchy-Schwarz in each cell finishes. Arcs: off boundedly many ordinates (leading coefficient
or discriminant zero) the real roots are continuous functions.
-/

open Finset
open scoped Classical
namespace E101Cell

variable {α β : Type*}

lemma cs (U V : Finset α) (q : α → α → Prop) (M : ℕ)
    (h : ∀ v ∈ V, (V.filter fun v' => M < (U.filter fun u => q u v ∧ q u v').card).card ≤ M) :
    (∑ u ∈ U, (V.filter fun v => q u v).card) ^ 2 ≤
      U.card * (M * V.card ^ 2 + M * ∑ u ∈ U, (V.filter fun v => q u v).card) := by
  have hdc : ∑ u ∈ U, (V.filter fun v => q u v).card = ∑ v ∈ V, (U.filter fun u => q u v).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow q
  have h2 : ∑ u ∈ U, (V.filter fun v => q u v).card ^ 2 =
      ∑ v ∈ V, ∑ v' ∈ V, (U.filter fun u => q u v ∧ q u v').card := by
    have e : ∀ u ∈ U, (V.filter fun v => q u v).card ^ 2 = ∑ v ∈ V, ∑ v' ∈ V, if q u v ∧ q u v' then 1 else 0 := by
      intro u _
      rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
      by_cases a : q u v <;> by_cases b : q u v' <;> simp [a, b]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.card_filter]
  have h3 : ∑ u ∈ U, (V.filter fun v => q u v).card ^ 2 ≤ M * V.card ^ 2 + M * ∑ u ∈ U, (V.filter fun v => q u v).card := by
    rw [h2, hdc]
    have : ∀ v ∈ V, ∑ v' ∈ V, (U.filter fun u => q u v ∧ q u v').card ≤ M * V.card + M * (U.filter fun u => q u v).card := by
      intro v hv
      rw [← Finset.sum_filter_add_sum_filter_not V (fun v' => M < (U.filter fun u => q u v ∧ q u v').card), add_comm]
      refine add_le_add ?_ ?_
      · calc _ ≤ ∑ v' ∈ V.filter (fun v' => ¬ M < (U.filter fun u => q u v ∧ q u v').card), M :=
              Finset.sum_le_sum fun v' hv' => not_lt.1 (Finset.mem_filter.1 hv').2
          _ ≤ M * V.card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
              exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
      · calc _ ≤ ∑ v' ∈ V.filter (fun v' => M < (U.filter fun u => q u v ∧ q u v').card), (U.filter fun u => q u v).card :=
              Finset.sum_le_sum fun v' _ => Finset.card_le_card fun u hu => by
                rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
          _ ≤ _ := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (h v hv)
    calc _ ≤ ∑ v ∈ V, (M * V.card + M * (U.filter fun u => q u v).card) := Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
  calc _ ≤ U.card * ∑ u ∈ U, (V.filter fun v => q u v).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := Nat.mul_le_mul_left _ h3

lemma solve (I m M k A : ℝ) (hA : 0 < A) (hm : 0 ≤ m) (hM : 0 ≤ M) (hI : 0 ≤ I)
    (h : I ^ 2 ≤ m * (M * k ^ 2 + M * I)) : I ≤ (A + M) * m + M * k ^ 2 / A := by
  by_contra hc
  push Not at hc
  set y := M * k ^ 2 / A
  have hy : 0 ≤ y := by positivity
  have hyA : M * k ^ 2 = A * y := by simp only [y]; field_simp
  rw [hyA] at h
  have h1 : 0 ≤ A * m := by positivity
  have h2 : A * m + y < I - M * m := by linarith
  have h3 : I * (I - M * m) ≤ m * (A * y) := by nlinarith
  have h4 : A * m + y ≤ I := by nlinarith [mul_nonneg hM hm]
  have h5 : (A * m + y) * (A * m + y) ≤ I * (I - M * m) := mul_le_mul h4 h2.le (by linarith) hI
  have h6 : A * m * y ≤ (A * m + y) * (A * m + y) := by nlinarith
  have h7 : I * (I - M * m) = A * m * y := by nlinarith
  have h8 : A * m * A * m + A*m*y + y * y ≤ 0 := by nlinarith
  have h9 : 0 ≤ A * m * y := by positivity
  have h10 : y = 0 := by nlinarith [sq_nonneg (A * m), sq_nonneg y]
  have h11 : A * m = 0 := by nlinarith [sq_nonneg (A * m), sq_nonneg y]
  rw [h10, h11] at h2 h4
  have : 0 < I * (I - M * m) := mul_pos (by nlinarith [mul_nonneg hM hm]) (by linarith)
  rw [h7, h10] at this
  simp at this

set_option maxHeartbeats 2000000 in
theorem engine (S : Finset α) (R : α → α → α → Prop) (Λ : Finset β) (b : α → Option β)
    (w x0 K M L : ℕ) (hL : 0 < L)
    (hR1 : ∀ u z, (S.filter fun v => R u v z).card ≤ 4)
    (hR2 : ∀ u v, (S.filter fun z => R u v z).card ≤ 4)
    (hΛ : ∀ p ∈ S, ∀ l, b p = some l → l ∈ Λ)
    (hw : ∀ l, (S.filter fun p => b p = some l).card ≤ w)
    (hx : (S.filter fun p => b p = none).card ≤ x0)
    (hP : ∀ u ∈ S, ((Λ ×ˢ Λ).filter fun ij => ∃ v ∈ S, ∃ z ∈ S, b v = some ij.1 ∧ b z = some ij.2 ∧
      R u v z ∧ b u ≠ some ij.1 ∧ b u ≠ some ij.2).card ≤ K * Λ.card)
    (q : α × α → α × α → Prop)
    (hq : ∀ u v, q u v → ∃ z ∈ S, R u.1 v.1 z ∧ R u.2 v.2 z)
    (Good : Finset (α × α)) (hG : Good ⊆ S ×ˢ S)
    (hov : ∀ v ∈ Good, (Good.filter fun v' => M < ((S ×ˢ S).filter fun u => q u v ∧ q u v').card).card ≤ M)
    (A : ℝ) (hA : 0 < A) :
    ((∑ v ∈ Good, ((S ×ˢ S).filter fun u => q u v).card : ℕ) : ℝ) ≤
      (S.card : ℝ) ^ 2 * (16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L)) +
      (A + M) * ((S.card : ℝ) ^ 2 * (Λ.card * L ^ 2)) + (Λ.card : ℝ) ^ 2 * (M * ((w : ℝ) ^ 2) ^ 2 / A) := by
  set P : α → Finset (β × β) := fun u => (Λ ×ˢ Λ).filter fun ij => ∃ v ∈ S, ∃ z ∈ S, b v = some ij.1 ∧ b z = some ij.2 ∧
      R u v z ∧ b u ≠ some ij.1 ∧ b u ≠ some ij.2
  set row : α → β → Finset β := fun u j => Λ.filter fun i => (i, j) ∈ P u
  set bad : α → Finset β := fun u => Λ.filter fun j => L < (row u j).card
  have hbad : ∀ u ∈ S, (bad u).card * L ≤ K * Λ.card := by
    intro u hu
    refine le_trans ?_ (hP u hu)
    calc (bad u).card * L ≤ ∑ j ∈ bad u, (row u j).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ fun j hj => (Finset.mem_filter.1 hj).2.le
      _ = ((bad u).sigma fun j => row u j).card := (Finset.card_sigma _ _).symm
      _ ≤ (P u).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x.2, x.1)) ?_ ?_
          · rintro ⟨j, i⟩ hx
            have := (Finset.mem_sigma.1 (Finset.mem_coe.1 hx)).2
            exact Finset.mem_coe.2 (Finset.mem_filter.1 this).2
          · rintro ⟨j, i⟩ _ ⟨j', i'⟩ _ h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; rfl
  set cells : α × α → Finset (β × β) := fun u =>
    (Λ.filter fun j => (row u.1 j).card ≤ L ∧ (row u.2 j).card ≤ L).biUnion fun j => row u.1 j ×ˢ row u.2 j
  have hcells : ∀ u, (cells u).card ≤ Λ.card * L ^ 2 := by
    intro u
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ (Λ.filter fun j => (row u.1 j).card ≤ L ∧ (row u.2 j).card ≤ L), L ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := (Finset.mem_filter.1 hj).2
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul this.1 this.2
      _ ≤ _ := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hcellsub : ∀ u, cells u ⊆ Λ ×ˢ Λ := by
    intro u c hc
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hc
    rw [Finset.mem_product] at hj ⊢
    exact ⟨(Finset.mem_filter.1 hj.1).1, (Finset.mem_filter.1 hj.2).1⟩
  -- sets of bad points
  set Zb : α × α → Finset α := fun u => S.filter (fun z => b z = none) ∪ S.filter (fun z => b z = b u.1 ∧ b z ≠ none) ∪
    S.filter (fun z => b z = b u.2 ∧ b z ≠ none) ∪ (bad u.1 ∪ bad u.2).biUnion fun j => S.filter fun z => b z = some j
  set Vb : α → Finset α := fun u => S.filter (fun z => b z = none) ∪ S.filter (fun z => b z = b u ∧ b z ≠ none)
  have hself : ∀ u, (S.filter (fun z => b z = b u ∧ b z ≠ none)).card ≤ w := by
    intro u
    cases hbu : b u with
    | none => simp
    | some l =>
      refine le_trans (Finset.card_le_card fun z hz => ?_) (hw l)
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1⟩
  have hVb : ∀ u, (Vb u).card ≤ x0 + w := fun u =>
    (Finset.card_union_le _ _).trans (add_le_add hx (hself u))
  have hZb : ∀ u ∈ S ×ˢ S, ((Zb u).card : ℝ) ≤ x0 + 2 * w + 2 * K * Λ.card * w / L := by
    intro u hu
    rw [Finset.mem_product] at hu
    have h1 : (Zb u).card ≤ x0 + w + w + ((bad u.1).card + (bad u.2).card) * w := by
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (add_le_add ?_ (hself u.2))
        exact (Finset.card_union_le _ _).trans (add_le_add hx (hself u.1))
      · refine Finset.card_biUnion_le.trans ?_
        calc _ ≤ ∑ j ∈ bad u.1 ∪ bad u.2, w := Finset.sum_le_sum fun j _ => hw j
          _ ≤ _ := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
    have h2 : ((Zb u).card : ℝ) ≤ x0 + w + w + ((bad u.1).card + (bad u.2).card) * w := by exact_mod_cast h1
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have b1 : ((bad u.1).card : ℝ) ≤ K * Λ.card / L := by
      rw [le_div_iff₀ hL']; exact_mod_cast hbad u.1 hu.1
    have b2 : ((bad u.2).card : ℝ) ≤ K * Λ.card / L := by
      rw [le_div_iff₀ hL']; exact_mod_cast hbad u.2 hu.2
    have b3 : (((bad u.1).card : ℝ) + (bad u.2).card) * w ≤ (K * Λ.card / L + K * Λ.card / L) * w := by gcongr
    calc _ ≤ _ := h2
      _ ≤ x0 + w + w + (K * Λ.card / L + K * Λ.card / L) * w := by linarith
      _ = _ := by ring
  set kept : α × α → Finset (α × α) := fun u => Good.filter fun v => q u v ∧ ∃ c ∈ cells u, b v.1 = some c.1 ∧ b v.2 = some c.2
  have hlost : ∀ u ∈ S ×ˢ S, ((Good.filter fun v => q u v).card : ℝ) ≤ (kept u).card + 16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L) := by
    intro u hu
    have hu' := Finset.mem_product.1 hu
    have sub : (Good.filter fun v => q u v) ⊆ kept u ∪
        (((Zb u).biUnion fun z => (S.filter fun v => R u.1 v z) ×ˢ (S.filter fun v => R u.2 v z)) ∪
        (((Vb u.1).biUnion fun v1 => (S.filter fun z => R u.1 v1 z).biUnion fun z => {v1} ×ˢ (S.filter fun v => R u.2 v z)) ∪
        ((Vb u.2).biUnion fun v2 => (S.filter fun z => R u.2 v2 z).biUnion fun z => (S.filter fun v => R u.1 v z) ×ˢ {v2}))) := by
      intro v hv
      obtain ⟨hvG, hqv⟩ := Finset.mem_filter.1 hv
      obtain ⟨z, hz, hz1, hz2⟩ := hq u v hqv
      have hvS := Finset.mem_product.1 (hG hvG)
      by_cases c1 : z ∈ Zb u
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨z, c1, ?_⟩))
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hvS.1, hz1⟩, Finset.mem_filter.2 ⟨hvS.2, hz2⟩⟩
      by_cases c2 : v.1 ∈ Vb u.1
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨v.1, c2, ?_⟩)))
        refine Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨hz, hz1⟩, ?_⟩
        exact Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_filter.2 ⟨hvS.2, hz2⟩⟩
      by_cases c3 : v.2 ∈ Vb u.2
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v.2, c3, ?_⟩)))
        refine Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨hz, hz2⟩, ?_⟩
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hvS.1, hz1⟩, Finset.mem_singleton_self _⟩
      refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hvG, hqv, ?_⟩)
      have vb : ∀ (y : α) (v : α), v ∈ S → v ∉ Vb y → ∃ i, b v = some i ∧ b y ≠ some i := by
        intro y v hv hn
        cases hbv : b v with
        | none => exact absurd (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, hbv⟩)) hn
        | some i =>
          refine ⟨i, rfl, fun hy => hn (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, ?_, ?_⟩))⟩
          · rw [hbv, hy]
          · simp [hbv]
      obtain ⟨i, hi, hiu⟩ := vb u.1 v.1 hvS.1 c2
      obtain ⟨i', hi', hiu'⟩ := vb u.2 v.2 hvS.2 c3
      cases hbz : b z with
      | none =>
        exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, hbz⟩)))) c1
      | some j =>
        have hj1 : b u.1 ≠ some j := fun h => c1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hz, by rw [hbz, h], by simp [hbz]⟩))))
        have hj2 : b u.2 ≠ some j := fun h => c1 (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hz, by rw [hbz, h], by simp [hbz]⟩)))
        have hjb : j ∉ bad u.1 ∪ bad u.2 := fun h => c1 (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨j, h, Finset.mem_filter.2 ⟨hz, hbz⟩⟩))
        have hjΛ := hΛ z hz j hbz
        have hiΛ := hΛ _ hvS.1 i hi
        have hiΛ' := hΛ _ hvS.2 i' hi'
        rw [Finset.mem_union, not_or] at hjb
        have g1 : (row u.1 j).card ≤ L := by
          by_contra hh; exact hjb.1 (Finset.mem_filter.2 ⟨hjΛ, not_le.1 hh⟩)
        have g2 : (row u.2 j).card ≤ L := by
          by_contra hh; exact hjb.2 (Finset.mem_filter.2 ⟨hjΛ, not_le.1 hh⟩)
        refine ⟨(i, i'), Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨hjΛ, g1, g2⟩, Finset.mem_product.2 ⟨?_, ?_⟩⟩, hi, hi'⟩
        · exact Finset.mem_filter.2 ⟨hiΛ, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hiΛ, hjΛ⟩, v.1, hvS.1, z, hz, hi, hbz, hz1, hiu, hj1⟩⟩
        · exact Finset.mem_filter.2 ⟨hiΛ', Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hiΛ', hjΛ⟩, v.2, hvS.2, z, hz, hi', hbz, hz2, hiu', hj2⟩⟩
    have n1 : ((Zb u).biUnion fun z => (S.filter fun v => R u.1 v z) ×ˢ (S.filter fun v => R u.2 v z)).card ≤ (Zb u).card * 16 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hR1 u.1 z) (hR1 u.2 z)
    have n2 : ((Vb u.1).biUnion fun v1 => (S.filter fun z => R u.1 v1 z).biUnion fun z => {v1} ×ˢ (S.filter fun v => R u.2 v z)).card ≤ (Vb u.1).card * 16 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun v1 _ => ?_
      refine (Finset.card_biUnion_le_card_mul _ _ 4 fun z _ => ?_).trans (Nat.mul_le_mul_right 4 (hR2 u.1 v1))
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact hR1 u.2 z
    have n3 : ((Vb u.2).biUnion fun v2 => (S.filter fun z => R u.2 v2 z).biUnion fun z => (S.filter fun v => R u.1 v z) ×ˢ {v2}).card ≤ (Vb u.2).card * 16 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun v2 _ => ?_
      refine (Finset.card_biUnion_le_card_mul _ _ 4 fun z _ => ?_).trans (Nat.mul_le_mul_right 4 (hR2 u.2 v2))
      rw [Finset.card_product, Finset.card_singleton, mul_one]
      exact hR1 u.1 z
    have tot : (Good.filter fun v => q u v).card ≤ (kept u).card + ((Zb u).card * 16 + ((Vb u.1).card * 16 + (Vb u.2).card * 16)) :=
      (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add le_rfl
        ((Finset.card_union_le _ _).trans (add_le_add n1 ((Finset.card_union_le _ _).trans (add_le_add n2 n3))))))
    have tot' : ((Good.filter fun v => q u v).card : ℝ) ≤ (kept u).card + ((Zb u).card * 16 + ((Vb u.1).card * 16 + (Vb u.2).card * 16)) := by exact_mod_cast tot
    have v1 : ((Vb u.1).card : ℝ) ≤ x0 + w := by exact_mod_cast hVb u.1
    have v2 : ((Vb u.2).card : ℝ) ≤ x0 + w := by exact_mod_cast hVb u.2
    have := hZb u hu
    linarith
  -- cells
  set Uc : β × β → Finset (α × α) := fun c => (S ×ˢ S).filter fun u => c ∈ cells u
  set Vc : β × β → Finset (α × α) := fun c => Good.filter fun v => b v.1 = some c.1 ∧ b v.2 = some c.2
  set I : β × β → ℕ := fun c => ∑ u ∈ Uc c, ((Vc c).filter fun v => q u v).card
  have hkept : ∑ u ∈ S ×ˢ S, (kept u).card ≤ ∑ c ∈ Λ ×ˢ Λ, I c := by
    have e : ∑ c ∈ Λ ×ˢ Λ, I c = ∑ u ∈ S ×ˢ S, ∑ c ∈ cells u, ((Vc c).filter fun v => q u v).card := by
      simp only [I, Uc, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext c
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hcellsub u h, h⟩⟩
    rw [e]
    refine Finset.sum_le_sum fun u _ => ?_
    refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_biUnion_le (s := cells u) (t := fun c => (Vc c).filter fun v => q u v))
    obtain ⟨h1, h2, c, hc, h3⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, h3⟩, h2⟩⟩
  have hVc : ∀ c, (Vc c).card ≤ w ^ 2 := by
    intro c
    have : Vc c ⊆ (S.filter fun p => b p = some c.1) ×ˢ (S.filter fun p => b p = some c.2) := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
      have := Finset.mem_product.1 (hG h1)
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨this.1, h2⟩, Finset.mem_filter.2 ⟨this.2, h3⟩⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (hw _) (hw _)
  have hI : ∀ c, (I c : ℝ) ≤ (A + M) * (Uc c).card + M * ((w : ℝ) ^ 2) ^ 2 / A := by
    intro c
    have h1 := cs (Uc c) (Vc c) q M (by
      intro v hv
      refine le_trans (Finset.card_le_card fun v' hv' => ?_) (hov v (Finset.mem_filter.1 hv).1)
      rw [Finset.mem_filter] at hv' ⊢
      refine ⟨(Finset.mem_filter.1 hv'.1).1, lt_of_lt_of_le hv'.2 (Finset.card_le_card fun u hu => ?_)⟩
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨(Finset.mem_filter.1 hu.1).1, hu.2⟩)
    have h2 : ((I c : ℕ) : ℝ) ^ 2 ≤ (Uc c).card * (M * ((Vc c).card : ℝ) ^ 2 + M * I c) := by exact_mod_cast h1
    have h3 : ((Vc c).card : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast hVc c
    refine solve (I c) (Uc c).card M ((w : ℝ) ^ 2) A hA (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h2.trans ?_)
    have hMn : (0:ℝ) ≤ M := Nat.cast_nonneg _
    have hVn : (0:ℝ) ≤ (Vc c).card := Nat.cast_nonneg _
    have h4 : ((Vc c).card : ℝ) ^ 2 ≤ ((w : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hVn h3 2
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h4 hMn) le_rfl) (Nat.cast_nonneg _)
  have hUc : ∑ c ∈ Λ ×ˢ Λ, (Uc c).card ≤ S.card ^ 2 * (Λ.card * L ^ 2) := by
    have : ∑ c ∈ Λ ×ˢ Λ, (Uc c).card = ∑ u ∈ S ×ˢ S, ((Λ ×ˢ Λ).filter fun c => c ∈ cells u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c u => c ∈ cells u)
    rw [this]
    calc _ ≤ ∑ u ∈ S ×ˢ S, Λ.card * L ^ 2 := Finset.sum_le_sum fun u _ =>
          (Finset.card_le_card fun c hc => (Finset.mem_filter.1 hc).2).trans (hcells u)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_product]; ring
  have hUc' : ∑ c ∈ Λ ×ˢ Λ, ((Uc c).card : ℝ) ≤ (S.card : ℝ) ^ 2 * (Λ.card * L ^ 2) := by exact_mod_cast hUc
  have hswap : ∑ v ∈ Good, ((S ×ˢ S).filter fun u => q u v).card = ∑ u ∈ S ×ˢ S, (Good.filter fun v => q u v).card :=
    (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow q).symm
  rw [hswap]
  push_cast
  calc ∑ u ∈ S ×ˢ S, ((Good.filter fun v => q u v).card : ℝ)
      ≤ ∑ u ∈ S ×ˢ S, (((kept u).card : ℝ) + 16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L)) := Finset.sum_le_sum hlost
    _ = ∑ u ∈ S ×ˢ S, ((kept u).card : ℝ) + (S.card : ℝ) ^ 2 * (16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ c ∈ Λ ×ˢ Λ, (I c : ℝ) + (S.card : ℝ) ^ 2 * (16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L)) := by
        gcongr; exact_mod_cast hkept
    _ ≤ ∑ c ∈ Λ ×ˢ Λ, ((A + M) * (Uc c).card + M * ((w : ℝ) ^ 2) ^ 2 / A) + (S.card : ℝ) ^ 2 * (16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L)) := by
        gcongr with c _; exact hI c
    _ = (A + M) * ∑ c ∈ Λ ×ˢ Λ, ((Uc c).card : ℝ) + (Λ.card : ℝ) ^ 2 * (M * ((w : ℝ) ^ 2) ^ 2 / A) + (S.card : ℝ) ^ 2 * (16 * (3 * x0 + 4 * w + 2 * K * Λ.card * w / L)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
        have : (A + M) * ∑ c ∈ Λ ×ˢ Λ, ((Uc c).card : ℝ) ≤ (A + M) * ((S.card : ℝ) ^ 2 * (Λ.card * L ^ 2)) := by gcongr
        linarith


/-- slope of `(r,s)` seen from `(a0,a1)`, as `dr/ds` -/
noncomputable def sl (a : ℝ × ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := (f s - a.1) / (s - a.2)

/-- pencil overlap -/
theorem pencil {β : Type*} (Λ : Finset β) (f : β → ℝ → ℝ) (lo hi : β → ℝ) (B : β → Finset ℝ)
    (hB : ∀ l ∈ Λ, ∀ s ∈ B l, s ∈ Set.Icc (lo l) (hi l))
    (hf : ∀ l ∈ Λ, ContinuousOn (f l) (Set.Icc (lo l) (hi l)))
    (a : ℝ × ℝ) (d : ℕ) (Λ' : Finset β) (hΛ' : Λ' ⊆ Λ)
    (hh : (Λ'.filter fun l => a.2 ∈ Set.Icc (lo l) (hi l)).card ≤ d)
    (hsl : ∀ m : ℝ, (Λ'.filter fun l => ∃ s ∈ Set.Icc (lo l) (hi l), s ≠ a.2 ∧ sl a (f l) s = m).card ≤ d) :
    ((Λ' ×ˢ Λ').filter fun ij => ∃ s ∈ B ij.1, ∃ t ∈ B ij.2,
      (s = a.2 ∧ t = a.2) ∨ (s ≠ a.2 ∧ t ≠ a.2 ∧ sl a (f ij.1) s = sl a (f ij.2) t)).card ≤ 4 * d * Λ.card := by
  set H := Λ'.filter fun l => a.2 ∈ Set.Icc (lo l) (hi l)
  set mn : β → ℝ := fun l => if h : (B l).Nonempty then ((B l).image (sl a (f l))).min' (h.image _) else 0
  set N : β → Finset β := fun i => Λ'.filter fun l => ∃ s ∈ Set.Icc (lo l) (hi l), s ≠ a.2 ∧ sl a (f l) s = mn i
  have key : ∀ i ∈ Λ', ∀ j ∈ Λ', i ∉ H → j ∉ H → ∀ s ∈ B i, ∀ t ∈ B j, sl a (f i) s = sl a (f j) t →
      mn j ≤ mn i → j ∈ N i := by
    intro i hi' j hj hiH hjH s hs t ht hst hm
    have hne : (B j).Nonempty := ⟨t, ht⟩
    have hni : (B i).Nonempty := ⟨s, hs⟩
    have m1 : mn i ≤ sl a (f i) s := by
      simp only [mn, hni, dif_pos]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
    obtain ⟨t0, ht0, hm0⟩ : ∃ t0 ∈ B j, sl a (f j) t0 = mn j := by
      have := Finset.min'_mem ((B j).image (sl a (f j))) (hne.image _)
      obtain ⟨t0, h1, h2⟩ := Finset.mem_image.1 this
      exact ⟨t0, h1, by simp only [mn, hne, dif_pos]; exact h2⟩
    have hna : ∀ s ∈ Set.Icc (lo j) (hi j), s ≠ a.2 := fun s hs h => hjH (Finset.mem_filter.2 ⟨hj, h ▸ hs⟩)
    have hcont : ContinuousOn (sl a (f j)) (Set.Icc (lo j) (hi j)) := by
      unfold sl
      exact ((hf j (hΛ' hj)).sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
        (fun s hs => sub_ne_zero.2 (hna s hs))
    have hmem : mn i ∈ Set.Icc (sl a (f j) t0) (sl a (f j) t) := ⟨by rw [hm0]; exact hm, by rw [← hst]; exact m1⟩
    obtain ⟨r, hr, hr'⟩ := (isPreconnected_Icc (a := lo j) (b := hi j)).intermediate_value (hB j (hΛ' hj) t0 ht0) (hB j (hΛ' hj) t ht) hcont hmem
    exact Finset.mem_filter.2 ⟨hj, r, hr, hna r hr, hr'⟩
  have sub : ((Λ' ×ˢ Λ').filter fun ij => ∃ s ∈ B ij.1, ∃ t ∈ B ij.2,
      (s = a.2 ∧ t = a.2) ∨ (s ≠ a.2 ∧ t ≠ a.2 ∧ sl a (f ij.1) s = sl a (f ij.2) t)) ⊆
      (H ×ˢ Λ' ∪ Λ' ×ˢ H) ∪ ((Λ'.biUnion fun i => {i} ×ˢ N i) ∪ (Λ'.biUnion fun j => N j ×ˢ {j})) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨h1, s, hs, t, ht, h⟩ := Finset.mem_filter.1 hij
    obtain ⟨hi', hj⟩ := Finset.mem_product.1 h1
    by_cases c1 : i ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.2 ⟨c1, hj⟩))
    by_cases c2 : j ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.2 ⟨hi', c2⟩))
    rcases h with ⟨h, _⟩ | ⟨_, _, hst⟩
    · exact absurd (Finset.mem_filter.2 ⟨hi', h ▸ hB i (hΛ' hi') s hs⟩) c1
    · rcases le_total (mn j) (mn i) with hm | hm
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi', ?_⟩))
        exact Finset.mem_product.2 ⟨Finset.mem_singleton_self _, key i hi' j hj c1 c2 s hs t ht hst hm⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, ?_⟩))
        exact Finset.mem_product.2 ⟨key j hj i hi' c2 c1 t ht s hs hst.symm hm, Finset.mem_singleton_self _⟩
  have hc := Finset.card_le_card hΛ'
  have n1 : (H ×ˢ Λ').card ≤ d * Λ.card := by
    rw [Finset.card_product]; exact Nat.mul_le_mul hh hc
  have n2 : (Λ' ×ˢ H).card ≤ d * Λ.card := by
    rw [Finset.card_product, mul_comm]; exact Nat.mul_le_mul hh hc
  have n3 : (Λ'.biUnion fun i => {i} ×ˢ N i).card ≤ d * Λ.card := by
    refine (Finset.card_biUnion_le_card_mul _ _ d fun i _ => ?_).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hc)
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact hsl _
  have n4 : (Λ'.biUnion fun j => N j ×ˢ {j}).card ≤ d * Λ.card := by
    refine (Finset.card_biUnion_le_card_mul _ _ d fun i _ => ?_).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hc)
    rw [Finset.card_product, Finset.card_singleton, mul_one]
    exact hsl _
  calc _ ≤ _ := Finset.card_le_card sub
    _ ≤ (d * Λ.card + d * Λ.card) + (d * Λ.card + d * Λ.card) :=
      (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans (add_le_add n1 n2))
        ((Finset.card_union_le _ _).trans (add_le_add n3 n4)))
    _ = _ := by ring

/-! ### Roots of a polynomial with polynomial coefficients -/
open Polynomial

noncomputable def ev (P : ℝ[X][X]) (s : ℝ) : ℝ[X] := P.map (evalRingHom s)

lemma ev_eval (P : ℝ[X][X]) (s y : ℝ) : (ev P s).eval y = ∑ i ∈ range (P.natDegree + 1), (P.coeff i).eval s * y ^ i := by
  rw [ev, eval_map, eval₂_eq_sum_range]
  simp

lemma ev_cont (P : ℝ[X][X]) : Continuous fun p : ℝ × ℝ => (ev P p.1).eval p.2 := by
  simp only [ev_eval]
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((P.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

lemma ev_deriv (P : ℝ[X][X]) (s : ℝ) : derivative (ev P s) = ev (derivative P) s := by
  simp [ev, derivative_map]

/-- good ordinate -/
def Gd (P : ℝ[X][X]) (s : ℝ) : Prop :=
  P.leadingCoeff.eval s ≠ 0 ∧ ∀ y, (ev P s).eval y = 0 → (ev (derivative P) s).eval y ≠ 0

noncomputable def rt (P : ℝ[X][X]) (s : ℝ) : Finset ℝ := (ev P s).roots.toFinset

lemma ev_ne (P : ℝ[X][X]) (s : ℝ) (h : Gd P s) : ev P s ≠ 0 := by
  intro h0
  have : (ev P s).coeff P.natDegree = 0 := by rw [h0]; simp
  rw [ev, coeff_map] at this
  exact h.1 this

lemma mem_rt (P : ℝ[X][X]) (s : ℝ) (h : Gd P s) (y : ℝ) : y ∈ rt P s ↔ (ev P s).eval y = 0 := by
  rw [rt, Multiset.mem_toFinset, mem_roots (ev_ne P s h)]; rfl

/-- near a good ordinate, roots are bounded -/
lemma rt_bdd (P : ℝ[X][X]) (hD : 0 < P.natDegree) (s0 : ℝ) (h : Gd P s0) :
    ∃ Rr : ℝ, ∀ᶠ s in nhds s0, ∀ y, (ev P s).eval y = 0 → |y| ≤ Rr := by
  set φ : ℝ → ℝ := fun s => (∑ i ∈ range P.natDegree, |(P.coeff i).eval s|) / |P.leadingCoeff.eval s|
  have hφ : ContinuousAt φ s0 := by
    refine ContinuousAt.div ?_ ?_ (abs_ne_zero.2 h.1)
    · exact (continuous_finset_sum _ fun i _ => (P.coeff i).continuous.abs).continuousAt
    · exact P.leadingCoeff.continuous.abs.continuousAt
  refine ⟨max 1 (φ s0 + 1), ?_⟩
  have e1 : ∀ᶠ s in nhds s0, φ s < φ s0 + 1 := hφ.eventually_lt continuousAt_const (by linarith)
  have e2 : ∀ᶠ s in nhds s0, P.leadingCoeff.eval s ≠ 0 := P.leadingCoeff.continuous.continuousAt.eventually_ne h.1
  filter_upwards [e1, e2] with s h1 h2 y hy
  by_contra hc
  push Not at hc
  have y1 : 1 < |y| := lt_of_le_of_lt (le_max_left _ _) hc
  have y2 : φ s < |y| := h1.trans (lt_of_le_of_lt (le_max_right _ _) hc)
  rw [ev_eval, sum_range_succ] at hy
  have e : |P.leadingCoeff.eval s| * |y| ^ P.natDegree ≤ (∑ i ∈ range P.natDegree, |(P.coeff i).eval s|) * |y| ^ (P.natDegree - 1) := by
    have : P.leadingCoeff.eval s * y ^ P.natDegree = - ∑ i ∈ range P.natDegree, (P.coeff i).eval s * y ^ i := by
      rw [leadingCoeff]; linarith
    rw [← abs_pow, ← abs_mul, this, abs_neg, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1.le (by have := mem_range.1 hi; omega)) (abs_nonneg _)
  have l0 : 0 < |P.leadingCoeff.eval s| := abs_pos.2 h2
  have : (∑ i ∈ range P.natDegree, |(P.coeff i).eval s|) < |P.leadingCoeff.eval s| * |y| := by
    rw [div_lt_iff₀ l0] at y2; linarith
  have p0 : 0 < |y| ^ (P.natDegree - 1) := by positivity
  have hp : |y| ^ P.natDegree = |y| * |y| ^ (P.natDegree - 1) := by
    conv_lhs => rw [show P.natDegree = (P.natDegree - 1) + 1 by omega, pow_succ]
    ring
  rw [hp] at e
  nlinarith

/-- local uniqueness: at most one root near any point -/
lemma loc_unique (P : ℝ[X][X]) (s0 y0 : ℝ) (h : Gd P s0) :
    ∃ ε > 0, ∀ᶠ s in nhds s0, ∀ y z, |y - y0| < ε → |z - y0| < ε → (ev P s).eval y = 0 → (ev P s).eval z = 0 →
      (y = z ∧ (ev P s0).eval y0 = 0) := by
  by_cases h0 : (ev P s0).eval y0 = 0
  · have hd := h.2 y0 h0
    have hc := (ev_cont (derivative P)).continuousAt (x := (s0, y0))
    have hev := hc.eventually_ne hd
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hpa] with s hs y z hy hz ey ez
    refine ⟨?_, h0⟩
    by_contra hne
    have aux : ∀ y z, y < z → |y - y0| < ε → |z - y0| < ε → (ev P s).eval y = 0 → (ev P s).eval z = 0 → False := by
      intro y z hlt hy hz ey ez
      obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (f := fun t => (ev P s).eval t) hlt (ev P s).continuous.continuousOn (by simp only [ey, ez])
      rw [Polynomial.deriv, ev_deriv] at hc'
      refine hab hs (hball (y := c) ?_) hc'
      rw [Real.dist_eq]
      rw [abs_lt] at hy hz ⊢
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact aux y z hl hy hz ey ez
    · exact aux z y hl hz hy ez ey
  · have hev := ((ev_cont P).continuousAt (x := (s0, y0))).eventually_ne h0
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hpa] with s hs y z hy hz ey ez
    exact absurd ey (hab hs (hball (by rw [Real.dist_eq]; exact hy)))

lemma card_le (P : ℝ[X][X]) (hD : 0 < P.natDegree) (s0 : ℝ) (h : Gd P s0) :
    ∀ᶠ s in nhds s0, Gd P s → (rt P s).card ≤ (rt P s0).card := by
  obtain ⟨Rr, hR⟩ := rt_bdd P hD s0 h
  choose ε hε hu using fun y => loc_unique P s0 y h
  obtain ⟨t, ht, hcov⟩ := (isCompact_Icc (a := -Rr) (b := Rr)).elim_nhds_subcover (fun y => Metric.ball y (ε y))
    (fun y _ => Metric.ball_mem_nhds y (hε y))
  have hall : ∀ᶠ s in nhds s0, ∀ y ∈ t, ∀ a b, |a - y| < ε y → |b - y| < ε y → (ev P s).eval a = 0 → (ev P s).eval b = 0 →
      (a = b ∧ (ev P s0).eval y = 0) := (Filter.eventually_all_finset t).2 fun y _ => hu y
  filter_upwards [hR, hall] with s h1 h2 hs
  have hcen : ∀ y ∈ rt P s, ∃ c ∈ t, |y - c| < ε c := by
    intro y hy
    have := h1 y ((mem_rt P s hs y).1 hy)
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hcov (abs_le.1 this : y ∈ Set.Icc (-Rr) Rr))
    obtain ⟨hct, hc⟩ := Set.mem_iUnion.1 hc
    exact ⟨c, hct, by rw [← Real.dist_eq]; exact hc⟩
  choose! c hct hc using hcen
  refine Finset.card_le_card_of_injOn c (fun y hy => ?_) (fun y hy z hz hyz => ?_)
  · rw [Finset.mem_coe, mem_rt P s0 h]
    exact (h2 _ (hct y hy) y y (hc y hy) (hc y hy) ((mem_rt P s hs y).1 hy) ((mem_rt P s hs y).1 hy)).2
  · exact (h2 _ (hct y hy) y z (hc y hy) (by rw [hyz]; exact hc z hz) ((mem_rt P s hs y).1 hy) ((mem_rt P s hs z).1 hz)).1

/-- persistence of a root -/
lemma persist (P : ℝ[X][X]) (s0 y0 : ℝ) (h : Gd P s0) (h0 : (ev P s0).eval y0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in nhds s0, ∃ y, |y - y0| < ε ∧ (ev P s).eval y = 0 := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 h0
  have hq : Q.eval y0 ≠ 0 := by
    have := h.2 y0 h0
    rw [← ev_deriv, hQ] at this
    simpa using this
  have hcq : Continuous fun y => Q.eval y * Q.eval y0 := Q.continuous.mul continuous_const
  have hev : ∀ᶠ y in nhds y0, 0 < Q.eval y * Q.eval y0 :=
    hcq.continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 hq))
  obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min ε ε' / 2
  have hη : 0 < η := by positivity
  have hη1 : η < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hε')) (min_le_left _ _)
  have hη2 : η < ε' := lt_of_lt_of_le (half_lt_self (lt_min hε hε')) (min_le_right _ _)
  have q1 : 0 < Q.eval (y0 + η) * Q.eval y0 := hball (by rw [Real.dist_eq]; simpa [abs_of_pos hη] using hη2)
  have q2 : 0 < Q.eval (y0 - η) * Q.eval y0 := hball (by rw [Real.dist_eq]; simpa [abs_of_pos hη] using hη2)
  have e1 : (ev P s0).eval (y0 + η) = η * Q.eval (y0 + η) := by rw [hQ]; simp
  have e2 : (ev P s0).eval (y0 - η) = -(η * Q.eval (y0 - η)) := by rw [hQ]; simp
  have qq : 0 < Q.eval (y0 + η) * Q.eval (y0 - η) := by
    have := mul_pos q1 q2
    have q0 : 0 < Q.eval y0 ^ 2 := by positivity
    have e : Q.eval (y0 + η) * Q.eval y0 * (Q.eval (y0 - η) * Q.eval y0) = Q.eval (y0 + η) * Q.eval (y0 - η) * Q.eval y0 ^ 2 := by ring
    rw [e] at this
    exact (mul_pos_iff_of_pos_right q0).1 this
  have neg : (ev P s0).eval (y0 + η) * (ev P s0).eval (y0 - η) < 0 := by
    rw [e1, e2]
    have := mul_pos (mul_pos hη hη) qq
    nlinarith
  have hc : Continuous fun s => (ev P s).eval (y0 + η) * (ev P s).eval (y0 - η) :=
    ((ev_cont P).comp (continuous_id.prodMk continuous_const)).mul ((ev_cont P).comp (continuous_id.prodMk continuous_const))
  have hev2 : ∀ᶠ s in nhds s0, (ev P s).eval (y0 + η) * (ev P s).eval (y0 - η) < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds neg)
  filter_upwards [hev2] with s hs
  have hle : y0 - η ≤ y0 + η := by linarith
  have hco : ContinuousOn (fun y => (ev P s).eval y) (Set.Icc (y0 - η) (y0 + η)) := (ev P s).continuous.continuousOn
  have fin : ∃ y ∈ Set.Icc (y0 - η) (y0 + η), (ev P s).eval y = 0 := by
    rcases mul_neg_iff.1 hs with ⟨p, n⟩ | ⟨n, p⟩
    · obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hle hco (show (0:ℝ) ∈ Set.Icc _ _ from ⟨n.le, p.le⟩)
      exact ⟨y, hy, hy'⟩
    · obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' hle hco (show (0:ℝ) ∈ Set.Icc _ _ from ⟨n.le, p.le⟩)
      exact ⟨y, hy, hy'⟩
  obtain ⟨y, hy, hy'⟩ := fin
  exact ⟨y, by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2], hy'⟩

noncomputable def fk (P : ℝ[X][X]) (k : ℕ) (s : ℝ) : ℝ :=
  if h : k < (rt P s).card then (rt P s).orderEmbOfFin rfl ⟨k, h⟩ else 0

lemma fk_mem (P : ℝ[X][X]) (k : ℕ) (s : ℝ) (h : k < (rt P s).card) : fk P k s ∈ rt P s := by
  rw [fk, dif_pos h]; exact Finset.orderEmbOfFin_mem _ _ _

lemma fk_inj (P : ℝ[X][X]) (k l : ℕ) (s : ℝ) (h : k < (rt P s).card) (h' : l < (rt P s).card)
    (e : fk P k s = fk P l s) : k = l := by
  rw [fk, fk, dif_pos h, dif_pos h'] at e
  have := ((rt P s).orderEmbOfFin rfl).injective e
  simpa using this

lemma fk_ex (P : ℝ[X][X]) (s y : ℝ) (h : y ∈ rt P s) : ∃ k, k < (rt P s).card ∧ fk P k s = y := by
  have : y ∈ Set.range ((rt P s).orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h
  obtain ⟨i, hi⟩ := this
  exact ⟨i, i.2, by rw [fk, dif_pos i.2]; exact hi⟩

lemma near (P : ℝ[X][X]) (hD : 0 < P.natDegree) (s0 : ℝ) (h : Gd P s0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in nhds s0, Gd P s → (rt P s).card = (rt P s0).card ∧ ∀ k < (rt P s0).card, |fk P k s - fk P k s0| < ε := by
  set N := (rt P s0).card
  set e0 := (rt P s0).orderEmbOfFin (rfl : (rt P s0).card = N)
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ i j, i < j → e0 i + 2 * δ ≤ e0 j := by
    have hfin : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ p : Fin N × Fin N, p.1 < p.2 → e0 p.1 + 2 * δ ≤ e0 p.2 := by
      rw [Filter.eventually_all]
      intro p
      by_cases hp : p.1 < p.2
      · have hlt := e0.strictMono hp
        have : ∀ᶠ δ in nhds (0:ℝ), e0 p.1 + 2 * δ < e0 p.2 := by
          have hc : Continuous fun δ : ℝ => e0 p.1 + 2 * δ := by fun_prop
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun δ h _ => h.le
      · exact Filter.Eventually.of_forall fun δ h => absurd h hp
    have hε' : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), δ ∈ Set.Ioo 0 ε := Ioo_mem_nhdsGT hε
    obtain ⟨δ, h1, h2⟩ := (hfin.and hε').exists
    exact ⟨δ, h2.1, h2.2.le, fun i j hij => h1 (i, j) hij⟩
  have hper : ∀ᶠ s in nhds s0, ∀ i : Fin N, ∃ y, |y - e0 i| < δ ∧ (ev P s).eval y = 0 := by
    rw [Filter.eventually_all]
    intro i
    exact persist P s0 (e0 i) h ((mem_rt P s0 h _).1 (Finset.orderEmbOfFin_mem _ _ _)) δ hδ
  filter_upwards [hper, card_le P hD s0 h] with s h1 h2 hs
  choose y hy hy0 using h1
  have hmono : StrictMono y := by
    intro i j hij
    have a1 := (abs_lt.1 (hy i)).2
    have a2 := (abs_lt.1 (hy j)).1
    have a3 := hgap.2 i j hij
    linarith
  have hmem : ∀ i, y i ∈ rt P s := fun i => (mem_rt P s hs _).2 (hy0 i)
  have hle : N ≤ (rt P s).card := by
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin N))) y (fun i _ => Finset.mem_coe.2 (hmem i)) hmono.injective.injOn
    simpa using this
  have hcard : (rt P s).card = N := le_antisymm (h2 hs) hle
  refine ⟨hcard, fun k hk => ?_⟩
  have hyu := Finset.orderEmbOfFin_unique hcard hmem hmono
  have hk' : k < (rt P s).card := by omega
  have e1 : fk P k s = y ⟨k, hk⟩ := by
    rw [fk, dif_pos hk', hyu]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
  have e2 : fk P k s0 = e0 ⟨k, hk⟩ := by rw [fk, dif_pos hk]
  rw [e1, e2]
  exact lt_of_lt_of_le (hy _) hgap.1

lemma card_const (P : ℝ[X][X]) (hD : 0 < P.natDegree) (I : Set ℝ) (hI : IsPreconnected I) (hg : ∀ s ∈ I, Gd P s)
    (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) : (rt P s).card = (rt P t).card := by
  refine hI.constant (f := fun s => (rt P s).card) ?_ hs ht
  intro s0 h0
  refine (tendsto_const_nhds (x := (rt P s0).card)).congr' ?_
  have := (near P hD s0 (hg s0 h0) 1 one_pos).filter_mono (nhdsWithin_le_nhds (s := I))
  filter_upwards [this, self_mem_nhdsWithin] with s h1 h2
  exact (h1 (hg s h2)).1.symm

lemma fk_cont (P : ℝ[X][X]) (hD : 0 < P.natDegree) (I : Set ℝ) (hg : ∀ s ∈ I, Gd P s)
    (k : ℕ) (hk : ∀ s ∈ I, k < (rt P s).card) : ContinuousOn (fk P k) I := by
  intro s0 h0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have := (near P hD s0 (hg s0 h0) ε hε).filter_mono (nhdsWithin_le_nhds (s := I))
  filter_upwards [this, self_mem_nhdsWithin] with s h1 h2
  rw [Real.dist_eq]
  exact (h1 (hg s h2)).2 k (hk s0 h0)

/-- number of bad ordinates below -/
noncomputable def kp (Bd : Finset ℝ) (s : ℝ) : ℕ := (Bd.filter (· < s)).card

lemma kp_mono (Bd : Finset ℝ) {s t : ℝ} (h : s ≤ t) : kp Bd s ≤ kp Bd t :=
  Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le h⟩

lemma kp_gap (Bd : Finset ℝ) {s t x : ℝ} (hs : s ∉ Bd) (ht : t ∉ Bd) (h : kp Bd s = kp Bd t) (hx : x ∈ Set.Icc s t) : x ∉ Bd := by
  intro hb
  have : (Bd.filter (· < s)) ⊂ (Bd.filter (· < t)) := by
    refine ⟨fun y hy => ?_, fun hc => ?_⟩
    · rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans_le (hx.1.trans hx.2)⟩
    · have hxt : x < t := lt_of_le_of_ne hx.2 fun e => ht (e ▸ hb)
      have := hc (Finset.mem_filter.2 ⟨hb, hxt⟩)
      exact absurd (Finset.mem_filter.1 this).2 (not_lt.2 hx.1)
  exact absurd h (Finset.card_lt_card this).ne

set_option maxHeartbeats 1000000 in
theorem blocks (P : ℝ[X][X]) (hD : 0 < P.natDegree) (Bd : Finset ℝ) (hBd : ∀ s, s ∉ Bd → Gd P s)
    (S : Finset (ℝ × ℝ)) (hS : ∀ p ∈ S, (ev P p.2).eval p.1 = 0) (w d : ℕ) (hw0 : 0 < w) (hdD : P.natDegree ≤ d)
    (hl1 : ∀ T : Finset (ℝ × ℝ), (∀ p ∈ T, (ev P p.2).eval p.1 = 0) → (∃ s0, ∀ p ∈ T, p.2 = s0) → T.card ≤ d)
    (hl2 : ∀ T : Finset (ℝ × ℝ), (∀ p ∈ T, (ev P p.2).eval p.1 = 0) → (∃ e m : ℝ, ∀ p ∈ T, p.1 = e + m * p.2) → T.card ≤ d) :
    ∃ (Λ : Finset (ℕ × ℕ × ℕ)) (b : ℝ × ℝ → Option (ℕ × ℕ × ℕ)),
      Λ.card ≤ S.card / w + (Bd.card + 1) * d ∧
      (∀ p ∈ S, ∀ l, b p = some l → l ∈ Λ) ∧
      (∀ l, (S.filter fun p => b p = some l).card ≤ w) ∧
      (S.filter fun p => b p = none).card ≤ Bd.card * d ∧
      ∀ u : ℝ × ℝ, ((Λ ×ˢ Λ).filter fun ij => ∃ v ∈ S, ∃ z ∈ S, b v = some ij.1 ∧ b z = some ij.2 ∧
        ((v.2 = u.2 ∧ z.2 = u.2) ∨ (v.2 ≠ u.2 ∧ z.2 ≠ u.2 ∧ (v.1 - u.1) / (v.2 - u.2) = (z.1 - u.1) / (z.2 - u.2)))).card
        ≤ 4 * d * Λ.card := by
  set S' := S.filter fun p => p.2 ∉ Bd
  have hS'g : ∀ p ∈ S', Gd P p.2 := fun p hp => hBd _ (Finset.mem_filter.1 hp).2
  have hS'b : ∀ p ∈ S', p.2 ∉ Bd := fun p hp => (Finset.mem_filter.1 hp).2
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  have hidx : ∀ p ∈ S', ∃ k, k < (rt P p.2).card ∧ fk P k p.2 = p.1 := fun p hp =>
    fk_ex P _ _ ((mem_rt P _ (hS'g p hp) _).2 (hS p (hS'S hp)))
  choose! ix hix hfx using hidx
  have hrtd : ∀ s, (rt P s).card ≤ d := fun s => by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans hdD))
  set arc : ℝ × ℝ → ℕ × ℕ := fun p => (kp Bd p.2, ix p)
  have arc_inj : ∀ p ∈ S', ∀ q ∈ S', arc p = arc q → p.2 = q.2 → p = q := by
    intro p hp q hq h1 h2
    have : ix p = ix q := (Prod.mk.inj h1).2
    refine Prod.ext ?_ h2
    rw [← hfx p hp, ← hfx q hq, this, h2]
  set rk : ℝ × ℝ → ℕ := fun p => (S'.filter fun q => arc q = arc p ∧ q.2 < p.2).card
  have rk_lt : ∀ p ∈ S', ∀ q ∈ S', arc p = arc q → p.2 < q.2 → rk p < rk q := by
    intro p hp q hq h1 h2
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hc => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1.trans h1, hx.2.2.trans h2⟩
    · have := hc (Finset.mem_filter.2 ⟨hp, h1, h2⟩)
      exact absurd (Finset.mem_filter.1 this).2.2 (lt_irrefl _)
  set lab : ℝ × ℝ → ℕ × ℕ × ℕ := fun p => (kp Bd p.2, ix p, rk p / w)
  have lab_arc : ∀ p q, lab p = lab q → arc p = arc q := by
    intro p q h
    simp only [lab, Prod.mk.injEq] at h
    simp only [arc, h.1, h.2.1]
  set b : ℝ × ℝ → Option (ℕ × ℕ × ℕ) := fun p => if p.2 ∈ Bd then none else some (lab p)
  set Λ := S'.image lab
  have hb : ∀ p ∈ S, ∀ l, b p = some l → p ∈ S' ∧ lab p = l := by
    intro p hp l h
    by_cases hB : p.2 ∈ Bd
    · simp [b, hB] at h
    · simp only [b, hB, if_false, Option.some.injEq] at h
      exact ⟨Finset.mem_filter.2 ⟨hp, hB⟩, h⟩
  -- fibres
  set Fb : ℕ × ℕ × ℕ → Finset (ℝ × ℝ) := fun l => S'.filter fun p => lab p = l
  have hFb : ∀ l, (Fb l).card ≤ w := by
    intro l
    have : (Fb l).card ≤ (Finset.Ico (l.2.2 * w) (l.2.2 * w + w)).card := by
      refine Finset.card_le_card_of_injOn rk (fun p hp => ?_) (fun p hp q hq h => ?_)
      · have := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        have hc : rk p / w = l.2.2 := by rw [← this]
        rw [Finset.mem_coe, Finset.mem_Ico, ← hc]
        exact ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_div_mul_add (a := rk p) hw0; omega⟩
      · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
        have ha := lab_arc p q (hp2.trans hq2.symm)
        rcases lt_trichotomy p.2 q.2 with h1 | h1 | h1
        · exact absurd h (rk_lt p hp1 q hq1 ha h1).ne
        · exact arc_inj p hp1 q hq1 ha h1
        · exact absurd h (rk_lt q hq1 p hp1 ha.symm h1).ne'
    simpa using this
  have hΛcard : Λ.card ≤ S.card / w + (Bd.card + 1) * d := by
    set Ar := S'.image arc
    have hAr : Ar.card ≤ (Bd.card + 1) * d := by
      have : Ar ⊆ range (Bd.card + 1) ×ˢ range d := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), Finset.mem_range.2 ?_⟩
        exact (hix p hp).trans_le (hrtd _)
      refine (Finset.card_le_card this).trans (by simp)
    have hsub : Λ ⊆ Ar.biUnion fun a => (range ((S'.filter fun p => arc p = a).card / w + 1)).image fun c => (a.1, a.2, c) := by
      intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
      refine Finset.mem_biUnion.2 ⟨arc p, Finset.mem_image_of_mem _ hp, Finset.mem_image.2 ⟨rk p / w, ?_, rfl⟩⟩
      refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.card_le_card fun q hq => ?_)))
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    have hsum : ∑ a ∈ Ar, (S'.filter fun p => arc p = a).card = S'.card :=
      (Finset.card_eq_sum_card_fiberwise (f := arc) (s := S') (t := Ar) fun p hp => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)).symm
    calc Λ.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Ar, ((S'.filter fun p => arc p = a).card / w + 1) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
          exact Finset.card_image_le.trans (by simp)
      _ = ∑ a ∈ Ar, ((S'.filter fun p => arc p = a).card / w) + Ar.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ S.card / w + (Bd.card + 1) * d := by
          refine add_le_add ?_ hAr
          refine (Nat.le_div_iff_mul_le hw0).2 ?_
          rw [Finset.sum_mul]
          calc _ ≤ ∑ a ∈ Ar, (S'.filter fun p => arc p = a).card := Finset.sum_le_sum fun a _ => Nat.div_mul_le_self _ _
            _ = S'.card := hsum
            _ ≤ S.card := Finset.card_le_card hS'S
  refine ⟨Λ, b, hΛcard, ?_, ?_, ?_, ?_⟩
  · intro p hp l h
    obtain ⟨h1, rfl⟩ := hb p hp l h
    exact Finset.mem_image_of_mem _ h1
  · intro l
    refine le_trans (Finset.card_le_card fun p hp => ?_) (hFb l)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := hb p h1 l h2
    exact Finset.mem_filter.2 ⟨h3, h4⟩
  · have : (S.filter fun p => b p = none) ⊆ Bd.biUnion fun s => S.filter fun p => p.2 = s := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      by_cases hB : p.2 ∈ Bd
      · exact Finset.mem_biUnion.2 ⟨p.2, hB, Finset.mem_filter.2 ⟨h1, rfl⟩⟩
      · simp [b, hB] at h2
    refine (Finset.card_le_card this).trans (Finset.card_biUnion_le_card_mul _ _ _ fun s _ => ?_)
    exact hl1 _ (fun p hp => hS p (Finset.mem_filter.1 hp).1) ⟨s, fun p hp => (Finset.mem_filter.1 hp).2⟩
  · intro u
    -- interval endpoints
    set B : ℕ × ℕ × ℕ → Finset ℝ := fun l => (Fb l).image Prod.snd
    have hBne : ∀ l ∈ Λ, (B l).Nonempty := by
      intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨p.2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, rfl⟩)⟩
    set lo : ℕ × ℕ × ℕ → ℝ := fun l => if h : (B l).Nonempty then (B l).min' h else 0
    set hi : ℕ × ℕ × ℕ → ℝ := fun l => if h : (B l).Nonempty then (B l).max' h else 0
    have hloB : ∀ l ∈ Λ, ∃ p ∈ Fb l, p.2 = lo l := by
      intro l hl
      have := Finset.min'_mem (B l) (hBne l hl)
      obtain ⟨p, hp, h⟩ := Finset.mem_image.1 this
      exact ⟨p, hp, by simp only [lo, hBne l hl, dif_pos]; exact h⟩
    have hhiB : ∀ l ∈ Λ, ∃ p ∈ Fb l, p.2 = hi l := by
      intro l hl
      have := Finset.max'_mem (B l) (hBne l hl)
      obtain ⟨p, hp, h⟩ := Finset.mem_image.1 this
      exact ⟨p, hp, by simp only [hi, hBne l hl, dif_pos]; exact h⟩
    have hBI : ∀ l ∈ Λ, ∀ s ∈ B l, s ∈ Set.Icc (lo l) (hi l) := by
      intro l hl s hs
      simp only [lo, hi, hBne l hl, dif_pos]
      exact ⟨Finset.min'_le _ _ hs, Finset.le_max' _ _ hs⟩
    have facts : ∀ l ∈ Λ, ∀ s ∈ Set.Icc (lo l) (hi l), Gd P s ∧ kp Bd s = l.1 ∧ l.2.1 < (rt P s).card := by
      intro l hl
      obtain ⟨p, hp, hpl⟩ := hloB l hl
      obtain ⟨q, hq, hql⟩ := hhiB l hl
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      have kpp : kp Bd p.2 = l.1 := by rw [← hp2]
      have kpq : kp Bd q.2 = l.1 := by rw [← hq2]
      have ixp : ix p = l.2.1 := by rw [← hp2]
      have hgood : ∀ s ∈ Set.Icc (lo l) (hi l), Gd P s := by
        intro s hs
        refine hBd s (kp_gap Bd (hS'b p hp1) (hS'b q hq1) (kpp.trans kpq.symm) ?_)
        rw [hpl, hql]; exact hs
      intro s hs
      refine ⟨hgood s hs, le_antisymm ?_ ?_, ?_⟩
      · rw [← kpq, hql]; exact kp_mono Bd hs.2
      · rw [← kpp, hpl]; exact kp_mono Bd hs.1
      · have hle : lo l ≤ hi l := hs.1.trans hs.2
        rw [card_const P hD (Set.Icc (lo l) (hi l)) isPreconnected_Icc hgood s (lo l) hs (Set.left_mem_Icc.2 hle), ← hpl, ← ixp]
        exact hix p hp1
    -- graphs are disjoint
    have disj : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∀ s, s ∈ Set.Icc (lo l) (hi l) → s ∈ Set.Icc (lo l') (hi l') →
        fk P l.2.1 s = fk P l'.2.1 s → l = l' := by
      have aux : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∀ s, s ∈ Set.Icc (lo l) (hi l) → s ∈ Set.Icc (lo l') (hi l') →
          l.1 = l'.1 → l.2.1 = l'.2.1 → ¬ l.2.2 < l'.2.2 := by
        intro l hl l' hl' s hs hs' e1 e2 hlt
        obtain ⟨p, hp, hpl⟩ := hhiB l hl
        obtain ⟨q, hq, hql⟩ := hloB l' hl'
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
        have ha : arc p = arc q := by
          have a1 : arc p = (l.1, l.2.1) := by rw [← hp2]
          have a2 : arc q = (l'.1, l'.2.1) := by rw [← hq2]
          rw [a1, a2, e1, e2]
        have c1 : rk p / w = l.2.2 := by rw [← hp2]
        have c2 : rk q / w = l'.2.2 := by rw [← hq2]
        have hle : q.2 ≤ p.2 := by rw [hpl, hql]; exact hs'.1.trans hs.2
        have : rk q ≤ rk p := by
          rcases hle.lt_or_eq with h | h
          · exact (rk_lt q hq1 p hp1 ha.symm h).le
          · rw [arc_inj q hq1 p hp1 ha.symm h]
        have := Nat.div_le_div_right (c := w) this
        omega
      intro l hl l' hl' s hs hs' hf
      obtain ⟨g, k1, i1⟩ := facts l hl s hs
      obtain ⟨_, k2, i2⟩ := facts l' hl' s hs'
      have e1 : l.1 = l'.1 := k1.symm.trans k2
      have e2 := fk_inj P _ _ s i1 i2 hf
      have e3 : l.2.2 = l'.2.2 := le_antisymm (not_lt.1 (aux l' hl' l hl s hs' hs e1.symm e2.symm)) (not_lt.1 (aux l hl l' hl' s hs hs' e1 e2))
      exact Prod.ext e1 (Prod.ext e2 e3)
    have onc : ∀ l ∈ Λ, ∀ s ∈ Set.Icc (lo l) (hi l), (ev P s).eval (fk P l.2.1 s) = 0 := fun l hl s hs =>
      (mem_rt P s (facts l hl s hs).1 _).1 (fk_mem P _ _ (facts l hl s hs).2.2)
    have pen := pencil Λ (fun l => fk P l.2.1) lo hi B hBI
      (fun l hl => fk_cont P hD _ (fun s hs => (facts l hl s hs).1) _ (fun s hs => (facts l hl s hs).2.2))
      u d Λ subset_rfl ?_ ?_
    · refine le_trans (Finset.card_le_card fun ij hij => ?_) pen
      rw [Finset.mem_filter] at hij ⊢
      obtain ⟨h1, v, hv, z, hz, hbv, hbz, h⟩ := hij
      obtain ⟨hv', lv⟩ := hb v hv _ hbv
      obtain ⟨hz', lz⟩ := hb z hz _ hbz
      refine ⟨h1, v.2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv', lv⟩), z.2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hz', lz⟩), ?_⟩
      have fv : fk P ij.1.2.1 v.2 = v.1 := by rw [← lv]; exact hfx v hv'
      have fz : fk P ij.2.2.1 z.2 = z.1 := by rw [← lz]; exact hfx z hz'
      simp only [sl, fv, fz]
      exact h
    · have : (Λ.filter fun l => u.2 ∈ Set.Icc (lo l) (hi l)).card =
          ((Λ.filter fun l => u.2 ∈ Set.Icc (lo l) (hi l)).image fun l => (fk P l.2.1 u.2, u.2)).card := by
        refine (Finset.card_image_of_injOn fun l hl l' hl' h => ?_).symm
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
        obtain ⟨a3, a4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl')
        exact disj l a1 l' a3 u.2 a2 a4 (Prod.mk.inj h).1
      rw [this]
      refine hl1 _ (fun p hp => ?_) ⟨u.2, fun p hp => ?_⟩
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
        exact onc l (Finset.mem_filter.1 hl).1 _ (Finset.mem_filter.1 hl).2
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
        rfl
    · intro m
      set F := Λ.filter fun l => ∃ s ∈ Set.Icc (lo l) (hi l), s ≠ u.2 ∧ sl u (fk P l.2.1) s = m
      have hex : ∀ l ∈ F, ∃ s ∈ Set.Icc (lo l) (hi l), s ≠ u.2 ∧ sl u (fk P l.2.1) s = m := fun l hl => (Finset.mem_filter.1 hl).2
      choose! st hst hst1 hst2 using hex
      have : F.card = (F.image fun l => (fk P l.2.1 (st l), st l)).card := by
        refine (Finset.card_image_of_injOn fun l hl l' hl' h => ?_).symm
        have hl := Finset.mem_coe.1 hl
        have hl' := Finset.mem_coe.1 hl'
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        refine disj l (Finset.mem_filter.1 hl).1 l' (Finset.mem_filter.1 hl').1 (st l) (hst l hl) (h2 ▸ hst l' hl') ?_
        rw [h1, h2]
      rw [this]
      refine hl2 _ (fun p hp => ?_) ⟨u.1 - m * u.2, m, fun p hp => ?_⟩
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
        exact onc l (Finset.mem_filter.1 hl).1 _ (hst l hl)
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
        have h1 := hst2 l hl
        have h2 := sub_ne_zero.2 (hst1 l hl)
        rw [sl, div_eq_iff h2] at h1
        simp only
        linarith

lemma sub_dvd (l : MvPolynomial (Fin 2) ℝ) (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (h : ∀ i, l ∣ MvPolynomial.X i - g i)
    (F : MvPolynomial (Fin 2) ℝ) : l ∣ F - MvPolynomial.aeval g F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := dvd_add hp hq
    rw [map_add]
    convert this using 1; ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    have := dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X i)) (dvd_mul_of_dvd_right (h i) (MvPolynomial.aeval g p))
    convert this using 1; ring

lemma ev_aeval (F : MvPolynomial (Fin 2) ℝ) (g : Fin 2 → MvPolynomial (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval g F) = MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma no_dvd (F l : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hl : l.totalDegree ≤ 1)
    (v : Fin 2 → ℝ) (hv : MvPolynomial.eval v l = 0) : ¬ l ∣ F := by
  rintro ⟨q, hq⟩
  rcases hF.isUnit_or_isUnit hq with h | h
  · have := h.map (MvPolynomial.eval v)
    rw [hv] at this
    exact not_isUnit_zero this
  · have h0 : q.totalDegree = 0 := ((MvPolynomial.isUnit_iff_totalDegree_of_isReduced).1 h).2
    have := MvPolynomial.totalDegree_mul l q
    rw [← hq, h0] at this
    omega

lemma no_line1 (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (e m : ℝ) :
    ¬ ∀ t : ℝ, MvPolynomial.eval ![e + m * t, t] F = 0 := by
  intro h
  set g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.C e + MvPolynomial.C m * MvPolynomial.X 1, MvPolynomial.X 1]
  have h0 : MvPolynomial.aeval g F = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [ev_aeval, map_zero, ← h (v 1)]
    congr 2
    ext i; fin_cases i <;> simp [g]
  have hd := sub_dvd (MvPolynomial.X 0 - g 0) g (by
    intro i; fin_cases i
    · exact dvd_rfl
    · simp [g]) F
  rw [h0, sub_zero] at hd
  refine no_dvd F _ hF h2 ?_ ![e, 0] ?_ hd
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · simp only [g, Matrix.cons_val_zero]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
  · simp [g]

lemma no_line2 (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (c : ℝ) :
    ¬ ∀ t : ℝ, MvPolynomial.eval ![t, c] F = 0 := by
  intro h
  set g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, MvPolynomial.C c]
  have h0 : MvPolynomial.aeval g F = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [ev_aeval, map_zero, ← h (v 0)]
    congr 2
    ext i; fin_cases i <;> simp [g]
  have hd := sub_dvd (MvPolynomial.X 1 - MvPolynomial.C c) g (by
    intro i; fin_cases i <;> simp [g]) F
  rw [h0, sub_zero] at hd
  refine no_dvd F _ hF h2 ?_ ![0, c] ?_ hd
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · simp

lemma ev_aeval1 (F : MvPolynomial (Fin 2) ℝ) (f : Fin 2 → ℝ[X]) (t : ℝ) :
    (MvPolynomial.aeval f F).eval t = MvPolynomial.eval (fun i => (f i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma restr_count (F : MvPolynomial (Fin 2) ℝ) (d : ℕ) (hd : F.totalDegree ≤ d) (f : Fin 2 → ℝ[X]) (hf : ∀ i, (f i).natDegree ≤ 1)
    (hne : ¬ ∀ t : ℝ, MvPolynomial.eval (fun i => (f i).eval t) F = 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T, MvPolynomial.eval (fun i => (f i).eval t) F = 0) : T.card ≤ d := by
  have hdeg := MvPolynomial.aeval_natDegree_le F hd f hf
  rw [mul_one] at hdeg
  have h0 : MvPolynomial.aeval f F ≠ 0 := fun h => hne fun t => by rw [← ev_aeval1, h, eval_zero]
  have : T ⊆ (MvPolynomial.aeval f F).roots.toFinset := fun t ht => by
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, ev_aeval1]; exact hT t ht
  exact (card_le_card this).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))

/-- `F` as a polynomial in the coordinate `0` over `ℝ[coordinate 1]` -/
noncomputable def toP (F : MvPolynomial (Fin 2) ℝ) : ℝ[X][X] := MvPolynomial.aeval ![X, C X] F

lemma toP_sum (F : MvPolynomial (Fin 2) ℝ) :
    toP F = ∑ μ ∈ F.support, C (C (F.coeff μ) * X ^ (μ 1)) * X ^ (μ 0) := by
  rw [toP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, C_mul, C_pow]
  have : (algebraMap ℝ ℝ[X][X]) (F.coeff μ) = C (C (F.coeff μ)) := rfl
  rw [this]; ring

lemma mu_le (F : MvPolynomial (Fin 2) ℝ) (μ : Fin 2 →₀ ℕ) (h : μ ∈ F.support) (i : Fin 2) : μ i ≤ F.totalDegree :=
  (MvPolynomial.le_degreeOf_of_mem_support i h).trans (MvPolynomial.degreeOf_le_totalDegree F i)

lemma toP_natDegree (F : MvPolynomial (Fin 2) ℝ) : (toP F).natDegree ≤ F.totalDegree := by
  rw [toP_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (mu_le F μ hμ 0)

lemma toP_coeff (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) : ((toP F).coeff k).natDegree ≤ F.totalDegree := by
  rw [toP_sum, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact (natDegree_C_mul_X_pow_le _ _).trans (mu_le F μ hμ 1)
  · simp

lemma toP_ev (F : MvPolynomial (Fin 2) ℝ) (r s : ℝ) : ((toP F).map (evalRingHom s)).eval r = MvPolynomial.eval ![r, s] F := by
  have : ((evalRingHom r).comp (mapRingHom (evalRingHom s))).comp (MvPolynomial.aeval ![X, C X] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X][X]).toRingHom
      = MvPolynomial.eval ![r, s] := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℝ →+* ℝ => φ F) this

lemma toP_irr (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) : Irreducible (toP F) := by
  let E : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] ℝ[X][X] :=
    (MvPolynomial.finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))
  have hE : E.toAlgHom = MvPolynomial.aeval (![X, C X] : Fin 2 → ℝ[X][X]) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · simp [E, MvPolynomial.finSuccEquiv_X_zero]
    · have : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.X (Fin.succ 0) := rfl
      simp [E, this, MvPolynomial.finSuccEquiv_X_succ]
  have : toP F = E F := (congrArg (fun φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X][X] => φ F) hE).symm
  rw [this]
  exact (MulEquiv.irreducible_iff E).2 hF

lemma syl_deg (P Q : ℝ[X][X]) (d m n : ℕ) (hP : ∀ k, (P.coeff k).natDegree ≤ d) (hQ : ∀ k, (Q.coeff k).natDegree ≤ d) :
    (resultant P Q m n).natDegree ≤ (m + n) * d := by
  rw [resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have : ∀ i ∈ (univ : Finset (Fin (m + n))), (sylvester P Q m n (σ i) i).natDegree ≤ d := by
    intro i _
    rw [sylvester, Matrix.of_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]; split_ifs
      · exact hQ _
      · simp
    · simp only [Fin.addCases_right]; split_ifs
      · exact hP _
      · simp
  refine (Finset.sum_le_sum this).trans (by simp)

/-- uniformly few bad ordinates -/
theorem bad_set (P : ℝ[X][X]) (hirr : Irreducible P) (hD : 0 < P.natDegree) (d : ℕ) (hd : P.natDegree ≤ d)
    (hc : ∀ k, (P.coeff k).natDegree ≤ d) :
    ∃ Bd : Finset ℝ, Bd.card ≤ d + 2 * d * d ∧ ∀ s, s ∉ Bd → P.leadingCoeff.eval s ≠ 0 ∧
      ∀ y, (P.map (evalRingHom s)).eval y = 0 → ((derivative P).map (evalRingHom s)).eval y ≠ 0 := by
  set Rs := resultant P (derivative P)
  have hdc : ∀ k, ((derivative P).coeff k).natDegree ≤ d := by
    intro k
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    have : ((k : ℝ[X]) + 1).natDegree = 0 := by
      have : ((k : ℝ[X]) + 1) = C ((k : ℝ) + 1) := by simp
      rw [this, natDegree_C]
    rw [this]; exact hc _
  have hRs0 : Rs ≠ 0 := by
    intro h0
    let K := FractionRing ℝ[X]
    let φ : ℝ[X] →+* K := algebraMap ℝ[X] K
    have hφ : Function.Injective φ := IsFractionRing.injective ℝ[X] K
    have hirr' : Irreducible (P.map φ) :=
      (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (hirr.isPrimitive hD.ne')).1 hirr
    have hsep : IsCoprime (P.map φ) (derivative (P.map φ)) := hirr'.separable
    have h1 : resultant (P.map φ) (derivative (P.map φ)) = 0 := by
      rw [derivative_map]
      have e1 : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective hφ P
      have e2 : ((derivative P).map φ).natDegree = (derivative P).natDegree := natDegree_map_eq_of_injective hφ _
      have := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree φ
      rw [e1, e2, this]
      change φ Rs = 0
      rw [h0, map_zero]
    exact (resultant_eq_zero_iff.1 h1).2 hsep
  have hl0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hirr.ne_zero
  refine ⟨(P.leadingCoeff * Rs).roots.toFinset, ?_, ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_mul_le.trans (add_le_add (hc _) ?_)))
    refine (syl_deg P (derivative P) d _ _ hc hdc).trans (Nat.mul_le_mul_right d ?_)
    have := natDegree_derivative_le P
    omega
  · intro s hs
    rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hl0 hRs0), IsRoot, eval_mul, mul_eq_zero, not_or] at hs
    refine ⟨hs.1, fun y hy hy' => hs.2 ?_⟩
    obtain ⟨p, q, _, _, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) (m := P.natDegree) (n := (derivative P).natDegree) le_rfl le_rfl (Or.inl hD.ne')
    have := congrArg (fun f => (f.map (evalRingHom s)).eval y) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hy, hy', zero_mul, add_zero, map_C, eval_C] at this
    exact this.symm

open EuclideanGeometry

lemma mf {γ : Type*} (p : γ → Prop) (inst : DecidablePred p) (s : Finset γ) (x : γ) :
    x ∈ @Finset.filter γ p inst s ↔ x ∈ s ∧ p x := Finset.mem_filter

lemma mem_line (u v z : ℝ²) (huv : u ≠ v) : z ∈ line[ℝ, u, v] ↔ (v 1 - u 1) * (z 0 - u 0) = (v 0 - u 0) * (z 1 - u 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]; ring
  · intro h
    by_cases h0 : v 0 - u 0 = 0
    · have h1 : v 1 - u 1 ≠ 0 := fun h1 => huv (by
        ext i; fin_cases i
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith)
      refine ⟨(z 1 - u 1) / (v 1 - u 1), ?_⟩
      have hz0 : z 0 - u 0 = 0 := by
        rw [h0, zero_mul] at h
        exact (mul_eq_zero.1 h).resolve_left h1
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply, h0]; linarith
      · simp [AffineMap.lineMap_apply]; field_simp; ring
    · refine ⟨(z 0 - u 0) / (v 0 - u 0), ?_⟩
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply]; field_simp; ring
      · simp [AffineMap.lineMap_apply]; field_simp; linarith

lemma four (S : Finset ℝ²) (h : NonCollinearFor 5 (S : Set ℝ²)) (x y : ℝ²) (T : Finset ℝ²) (hT : T ⊆ S)
    (hl : ∀ p ∈ T, p ∈ line[ℝ, x, y]) : T.card ≤ 4 := by
  by_contra hc
  obtain ⟨A, hA, hA5⟩ := Finset.exists_subset_card_eq (show 5 ≤ T.card by omega)
  refine h (A : Set ℝ²) (Finset.coe_subset.2 (hA.trans hT)) A.finite_toSet (by rw [Set.ncard_coe_finset]; exact hA5) ?_
  have hsub : (A : Set ℝ²) ⊆ (line[ℝ, x, y] : Set ℝ²) := fun p hp => hl p (hA (Finset.mem_coe.1 hp))
  have hc2 : Collinear ℝ (line[ℝ, x, y] : Set ℝ²) := by
    have h0 := collinear_pair ℝ x y
    rw [Collinear, ← direction_affineSpan] at h0 ⊢
    rwa [AffineSubspace.affineSpan_coe]
  exact hc2.subset hsub

def Rel (u v z : ℝ²) : Prop := u ≠ v ∧ z ≠ u ∧ z ≠ v ∧ z ∈ line[ℝ, u, v]

lemma rel_back (u v z : ℝ²) (h : Rel u v z) : v ∈ line[ℝ, u, z] := by
  rw [mem_line u z v h.2.1.symm]
  have := (mem_line u v z h.1).1 h.2.2.2
  linarith

lemma rel_slope (u v z : ℝ²) (h : Rel u v z) : (v 1 = u 1 ∧ z 1 = u 1) ∨
    (v 1 ≠ u 1 ∧ z 1 ≠ u 1 ∧ (v 0 - u 0) / (v 1 - u 1) = (z 0 - u 0) / (z 1 - u 1)) := by
  have e := (mem_line u v z h.1).1 h.2.2.2
  have ext2 : ∀ a b : ℝ², a 0 = b 0 → a 1 = b 1 → a = b := fun a b h0 h1 => by
    ext i; fin_cases i
    · exact h0
    · exact h1
  by_cases h1 : v 1 = u 1
  · left
    refine ⟨h1, ?_⟩
    rw [h1, sub_self, zero_mul] at e
    rcases mul_eq_zero.1 e.symm with h' | h'
    · exact absurd (ext2 u v (by linarith) h1.symm) h.1
    · linarith
  · right
    have hz : z 1 ≠ u 1 := by
      intro hz
      rw [hz, sub_self, mul_zero] at e
      rcases mul_eq_zero.1 e with h' | h'
      · exact h1 (by linarith)
      · exact h.2.1 (ext2 z u (by linarith) hz)
    refine ⟨h1, hz, ?_⟩
    rw [div_eq_div_iff (sub_ne_zero.2 h1) (sub_ne_zero.2 hz)]
    linarith

/-- main incidence bound with explicit constants -/
theorem bound (d M : ℕ) (S : Finset ℝ²) (hcol : NonCollinearFor 5 (S : Set ℝ²))
    (F : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hd : F.totalDegree ≤ d)
    (hS : ∀ p ∈ S, MvPolynomial.eval (fun i => p i) F = 0)
    (q : ℝ² × ℝ² → ℝ² × ℝ² → Prop) (hq : ∀ u v, q u v → ∃ z ∈ S, Rel u.1 v.1 z ∧ Rel u.2 v.2 z)
    (Good : Finset (ℝ² × ℝ²)) (hG : Good ⊆ S ×ˢ S)
    (hov : ∀ v ∈ Good, (Good.filter fun v' => M < ((S ×ˢ S).filter fun u => q u v ∧ q u v').card).card ≤ M)
    (w L : ℕ) (hw : 0 < w) (hL : 0 < L) (A : ℝ) (hA : 0 < A) :
    ∃ Tn : ℕ, Tn ≤ S.card / w + (d + 2 * d * d + 1) * d ∧
    ((∑ v ∈ Good, ((S ×ˢ S).filter fun u => q u v).card : ℕ) : ℝ) ≤
      (S.card : ℝ) ^ 2 * (16 * (3 * ((d + 2 * d * d) * d : ℕ) + 4 * w + 2 * (4 * d : ℕ) * Tn * w / L)) +
      (A + M) * ((S.card : ℝ) ^ 2 * (Tn * L ^ 2)) + (Tn : ℝ) ^ 2 * (M * ((w : ℝ) ^ 2) ^ 2 / A) := by
  by_cases hSe : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSe
    subst hSe
    have hGe : Good = ∅ := by simpa using hG
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp [hGe]
  set P := toP F
  have evP : ∀ r s, (ev P s).eval r = MvPolynomial.eval ![r, s] F := fun r s => toP_ev F r s
  have hirr : Irreducible P := toP_irr F hF
  have hPd : P.natDegree ≤ d := (toP_natDegree F).trans hd
  have hPc : ∀ k, (P.coeff k).natDegree ≤ d := fun k => (toP_coeff F k).trans hd
  set π : ℝ² → ℝ × ℝ := fun p => (p 0, p 1)
  have πinj : Function.Injective π := by
    intro a b h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    ext i; fin_cases i
    · exact h0
    · exact h1
  have hon : ∀ p ∈ S, (ev P (π p).2).eval (π p).1 = 0 := by
    intro p hp
    rw [evP, ← hS p hp]
    congr 2
    ext i; fin_cases i <;> rfl
  have hD : 0 < P.natDegree := by
    by_contra h0
    obtain ⟨c, hc⟩ := natDegree_eq_zero.1 (Nat.eq_zero_of_not_pos h0)
    obtain ⟨p, hp⟩ := hSe
    refine no_line2 F hF h2 (p 1) fun t => ?_
    have := hon p hp
    rw [← evP]
    simp only [ev, ← hc, map_C, eval_C] at this ⊢
    exact this
  obtain ⟨Bd, hBdc, hBd⟩ := bad_set P hirr hD d hPd hPc
  have hl1 : ∀ T : Finset (ℝ × ℝ), (∀ p ∈ T, (ev P p.2).eval p.1 = 0) → (∃ s0, ∀ p ∈ T, p.2 = s0) → T.card ≤ d := by
    rintro T hT ⟨s0, hs⟩
    have : T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn fun a ha b hb h =>
      Prod.ext h ((hs a ha).trans (hs b hb).symm)).symm
    rw [this]
    have fe : ∀ t : ℝ, (fun i => ((![X, C s0] : Fin 2 → ℝ[X]) i).eval t) = ![t, s0] := fun t => by
      ext i; fin_cases i <;> simp
    refine restr_count F d hd ![X, C s0] (fun i => by fin_cases i <;> simp) (fun h => no_line2 F hF h2 s0 fun t => ?_) _ fun t ht => ?_
    · rw [← fe]; exact h t
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      rw [fe, ← evP, ← hs p hp]; exact hT p hp
  have hl2 : ∀ T : Finset (ℝ × ℝ), (∀ p ∈ T, (ev P p.2).eval p.1 = 0) → (∃ e m : ℝ, ∀ p ∈ T, p.1 = e + m * p.2) → T.card ≤ d := by
    rintro T hT ⟨e, m, hs⟩
    have : T.card = (T.image Prod.snd).card := (Finset.card_image_of_injOn fun a ha b hb h =>
      Prod.ext (by rw [hs a ha, hs b hb, h]) h).symm
    rw [this]
    have fe : ∀ t : ℝ, (fun i => ((![C e + C m * X, X] : Fin 2 → ℝ[X]) i).eval t) = ![e + m * t, t] := fun t => by
      ext i; fin_cases i <;> simp
    refine restr_count F d hd ![C e + C m * X, X] (fun i => ?_) (fun h => no_line1 F hF h2 e m fun t => ?_) _ fun t ht => ?_
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; compute_degree
      · simp
    · rw [← fe]; exact h t
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      rw [fe, ← evP, ← hs p hp]; exact hT p hp
  obtain ⟨Λ, b, hΛ, hb1, hb2, hb3, hb4⟩ := blocks P hD Bd (fun s hs => hBd s hs) (S.image π)
    (fun p hp => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp; exact hon x hx) w d hw hPd hl1 hl2
  rw [Finset.card_image_of_injective _ πinj] at hΛ
  refine ⟨Λ.card, hΛ.trans (by gcongr), ?_⟩
  refine engine S Rel Λ (fun p => b (π p)) w ((d + 2 * d * d) * d) (4 * d) M L hL ?_ ?_ ?_ ?_ ?_ ?_ q hq Good hG hov A hA
  · intro u z
    exact four S hcol u z _ (Finset.filter_subset _ _) fun v hv => rel_back u v z (Finset.mem_filter.1 hv).2
  · intro u v
    exact four S hcol u v _ (Finset.filter_subset _ _) fun z hz => (Finset.mem_filter.1 hz).2.2.2.2
  · intro p hp l h
    exact hb1 _ (Finset.mem_image_of_mem _ hp) l h
  · intro l
    refine (Finset.card_le_card_of_injOn π (fun p hp => ?_) πinj.injOn).trans (hb2 l)
    have h := (mf _ _ _ _).1 (Finset.mem_coe.1 hp)
    exact Finset.mem_coe.2 ((mf _ _ _ _).2 ⟨Finset.mem_image_of_mem _ h.1, h.2⟩)
  · refine (Finset.card_le_card_of_injOn π (fun p hp => ?_) πinj.injOn).trans (hb3.trans (Nat.mul_le_mul_right d hBdc))
    have h := (mf _ _ _ _).1 (Finset.mem_coe.1 hp)
    exact Finset.mem_coe.2 ((mf _ _ _ _).2 ⟨Finset.mem_image_of_mem _ h.1, h.2⟩)
  · intro u _
    refine le_trans (Finset.card_le_card fun ij hij => ?_) (hb4 (π u))
    obtain ⟨h1, v, hv, z, hz, hbv, hbz, hR, _⟩ := (mf _ _ _ _).1 hij
    exact (mf _ _ _ _).2 ⟨h1, π v, Finset.mem_image_of_mem _ hv, π z, Finset.mem_image_of_mem _ hz, hbv, hbz, rel_slope u v z hR⟩

set_option maxHeartbeats 4000000 in
theorem final (d M : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
    NonCollinearFor 5 (S : Set ℝ²) → ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
    (∀ p ∈ S, MvPolynomial.eval (fun i => p i) F = 0) →
    ∀ q : ℝ² × ℝ² → ℝ² × ℝ² → Prop, (∀ u v, q u v → ∃ z ∈ S, Rel u.1 v.1 z ∧ Rel u.2 v.2 z) →
    ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
    (∀ v ∈ Good, (Good.filter fun v' => M < ((S ×ˢ S).filter fun u => q u v ∧ q u v').card).card ≤ M) →
    ((∑ v ∈ Good, ((S ×ˢ S).filter fun u => q u v).card : ℕ) : ℝ) ≤ η * (n : ℝ) ^ 3 := by
  set C0 : ℕ := (d + 2 * d * d + 1) * d
  set x0 : ℕ := (d + 2 * d * d) * d
  obtain ⟨L, hL⟩ := exists_nat_gt (4096 * d / η)
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hLp : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
  obtain ⟨t, ht⟩ := exists_nat_gt (1024 / η + 8192 * M * L ^ 2 / η ^ 2 + C0)
  have t1 : 1024 / η < t := lt_of_le_of_lt (by have : 0 ≤ 8192 * (M:ℝ) * L ^ 2 / η ^ 2 := by positivity
                                               have : (0:ℝ) ≤ C0 := Nat.cast_nonneg _
                                               linarith) ht
  have t2 : 8192 * (M:ℝ) * L ^ 2 / η ^ 2 < t := lt_of_le_of_lt (by have : 0 ≤ 1024 / η := by positivity
                                                                   have : (0:ℝ) ≤ C0 := Nat.cast_nonneg _
                                                                   linarith) ht
  have t3 : (C0:ℝ) < t := lt_of_le_of_lt (by have : 0 ≤ 1024 / η := by positivity
                                             have : 0 ≤ 8192 * (M:ℝ) * L ^ 2 / η ^ 2 := by positivity
                                             linarith) ht
  have htp : (0:ℝ) < t := lt_of_le_of_lt (Nat.cast_nonneg _) t3
  have htn : 0 < t := by exact_mod_cast htp
  obtain ⟨N, hN⟩ := exists_nat_gt (384 * x0 / η + 16 * M * t * L ^ 2 / η + t)
  refine ⟨N, fun n hn S hSn hcol F hF h2 hdF hS q hq Good hG hov => ?_⟩
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have n1 : 384 * (x0:ℝ) / η < n := by
    have : 0 ≤ 16 * (M:ℝ) * t * L ^ 2 / η := by positivity
    linarith
  have n2 : 16 * (M:ℝ) * t * L ^ 2 / η < n := by
    have : 0 ≤ 384 * (x0:ℝ) / η := by positivity
    linarith
  have n3 : (t:ℝ) < n := by
    have : 0 ≤ 384 * (x0:ℝ) / η := by positivity
    have : 0 ≤ 16 * (M:ℝ) * t * L ^ 2 / η := by positivity
    linarith
  have hnp : (0:ℝ) < n := htp.trans n3
  set w := n / t + 1
  set a : ℝ := η / (16 * t * L ^ 2)
  have ha : 0 < a := by positivity
  obtain ⟨T, hT, hb⟩ := bound d M S hcol F hF h2 hdF hS q hq Good hG hov w L (Nat.succ_pos _) (by exact_mod_cast hLp) (a * n) (by positivity)
  have hw : (w:ℝ) ≤ 2 * n / t := by
    have h1 : ((n / t : ℕ) : ℝ) ≤ n / t := Nat.cast_div_le
    have h2 : (1:ℝ) ≤ n / t := by rw [le_div_iff₀ htp]; linarith
    have : (w:ℝ) = ((n / t : ℕ) : ℝ) + 1 := by simp [w]
    rw [this, mul_div_assoc]; linarith
  have hT2 : (T:ℝ) ≤ 2 * t := by
    have h1 : S.card / w ≤ t := by
      refine Nat.div_le_of_le_mul ?_
      have := Nat.lt_mul_div_succ n htn
      calc S.card ≤ n := hSn
        _ ≤ t * (n / t + 1) := this.le
        _ = w * t := by rw [mul_comm]
    have h2 : T ≤ t + C0 := hT.trans (Nat.add_le_add_right h1 _)
    have h3 : (T:ℝ) ≤ t + C0 := by exact_mod_cast h2
    linarith
  have hs : (S.card:ℝ) ≤ n := by exact_mod_cast hSn
  have hTw : (T:ℝ) * w ≤ 4 * n := by
    calc (T:ℝ) * w ≤ (2 * t) * (2 * n / t) := by gcongr
      _ = 4 * n := by field_simp; ring
  have b1 : 3 * (x0:ℝ) + 4 * w + 2 * (4 * d : ℕ) * T * w / L ≤ (η / 128) * n + (η / 128) * n + (η / 128) * n := by
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [div_lt_iff₀ hη] at n1; linarith
    · have : 4 * (w:ℝ) ≤ 8 * n / t := by
        calc 4 * (w:ℝ) ≤ 4 * (2 * n / t) := by gcongr
          _ = _ := by ring
      refine this.trans ?_
      rw [div_le_iff₀ htp]
      rw [div_lt_iff₀ hη] at t1
      nlinarith
    · rw [div_le_iff₀ hLp]
      rw [div_lt_iff₀ hη] at hL
      push_cast
      have : 2 * (4 * (d:ℝ)) * T * w ≤ 2 * (4 * (d:ℝ)) * (4 * n) := by
        have := mul_le_mul_of_nonneg_left hTw (show (0:ℝ) ≤ 2 * (4 * (d:ℝ)) by positivity)
        linarith
      nlinarith
  have c1 : (S.card:ℝ) ^ 2 * (16 * (3 * (x0:ℝ) + 4 * w + 2 * (4 * d : ℕ) * T * w / L)) ≤ (3 * η / 8) * (n:ℝ) ^ 3 := by
    calc _ ≤ (n:ℝ) ^ 2 * (16 * ((η / 128) * n + (η / 128) * n + (η / 128) * n)) := by gcongr
      _ = _ := by ring
  have c2 : (a * n + M) * ((S.card:ℝ) ^ 2 * (T * L ^ 2)) ≤ (η / 4) * (n:ℝ) ^ 3 := by
    calc _ ≤ (a * n + M) * ((n:ℝ) ^ 2 * (2 * t * L ^ 2)) := by gcongr
      _ = (η / 8) * (n:ℝ) ^ 3 + 2 * M * t * L ^ 2 * (n:ℝ) ^ 2 := by simp only [a]; field_simp; ring
      _ ≤ (η / 8) * (n:ℝ) ^ 3 + (η / 8) * (n:ℝ) ^ 3 := by
          rw [div_lt_iff₀ hη] at n2
          have : 2 * (M:ℝ) * t * L ^ 2 ≤ (η / 8) * n := by linarith
          have := mul_le_mul_of_nonneg_right this (sq_nonneg (n:ℝ))
          nlinarith
      _ = _ := by ring
  have c3 : (T:ℝ) ^ 2 * (M * ((w:ℝ) ^ 2) ^ 2 / (a * n)) ≤ (η / 8) * (n:ℝ) ^ 3 := by
    calc _ ≤ (2 * (t:ℝ)) ^ 2 * (M * ((2 * n / t) ^ 2) ^ 2 / (a * n)) := by gcongr
      _ = (1024 * M * L ^ 2 / (t * η)) * (n:ℝ) ^ 3 := by simp only [a]; field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at t2
          nlinarith
  have hn3 : 0 ≤ η * (n:ℝ) ^ 3 := by positivity
  calc _ ≤ _ := hb
    _ ≤ (3 * η / 8) * (n:ℝ) ^ 3 + (η / 4) * (n:ℝ) ^ 3 + (η / 8) * (n:ℝ) ^ 3 := add_le_add (add_le_add c1 c2) c3
    _ ≤ _ := by linarith

end E101Cell

open EuclideanGeometry in
set_option maxHeartbeats 2000000 in
theorem OMAAncestorStep.parent_solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2.H3 := by
  intro d M c hc
  obtain ⟨N, hN⟩ := E101Cell.final d M (c ^ 2 / 2) (by positivity)
  refine ⟨N + 1, fun n hn S hSn hcol F hF h4 hd hS Good hG hov hcard hdeg => ?_⟩
  have key := hN n (by omega) S hSn hcol F hF (by omega) hd hS
    (fun u v => (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0) (by
        rintro u v ⟨⟨z, hz, h1, h2, h3, h4, h5, h6, _, h8, h9⟩, _⟩
        exact ⟨z, hz, ⟨h1, h3, h4, h8⟩, ⟨h2, h5, h6, h9⟩⟩) Good hG
  beta_reduce at hov hdeg
  have k1 := key fun v hv => le_trans (le_of_eq (by congr!)) (hov v hv)
  push_cast at k1
  have k2 : c ^ 2 * (n : ℝ) ^ 3 ≤ c ^ 2 / 2 * (n : ℝ) ^ 3 := by
    refine le_trans ?_ k1
    calc c ^ 2 * (n : ℝ) ^ 3 = (c * (n : ℝ) ^ 2) * (c * n) := by ring
      _ ≤ (Good.card : ℝ) * (c * n) := by gcongr
      _ = ∑ v ∈ Good, c * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv => (hdeg v hv).trans (le_of_eq (by congr!))
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : 0 < c ^ 2 * (n : ℝ) ^ 3 := by positivity
  linarith


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2_H3_R1.H2 := fun d M c hc => by
  obtain ⟨N, hN⟩ := OMAAncestorStep.parent_solution d M c hc
  exact ⟨N, fun n hn S hS hcap _ => hN n hn S hS hcap⟩
