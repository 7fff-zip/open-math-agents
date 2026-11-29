import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5

/-! Color pairs of witness secants to reduce to four matchings of secants. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R5 (anchor_line_cap_two)

/-- The conflict graph of two-element sets with multiplicity at most two
has maximum degree two, so three colors suffice. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (E : ℝ² → Finset (AffineSubspace ℝ ℝ²)),
    (∀ x ∈ S, (E x).card = 2) →
    (∀ L, (S.filter (fun x => L ∈ E x)).card ≤ 2) →
    ∃ color : ℝ² → Fin 3, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      color x = color y → Disjoint (E x) (E y)

/-- Each point in a class pairs two secants of its anchor block. Within
that class these pairs form a matching on the set of secants. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
    ∀ X : Fin 4 → Finset ℝ², (∀ i, X i ⊆ U) →
    ∀ E : Fin 4 → ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ i, ∀ x ∈ X i, (E i x).card = 2 ∧ ∀ L ∈ E i x,
      x ∈ L ∧ ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ line[ℝ, a, b] = L) →
    (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (E i x) (E i y)) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      ∃ p : Fin 4 → ℝ², Function.Injective p ∧ ∀ i, p i ∈ X i ∧ p i ∈ L) →
    (A.card : ℝ) < ε * (U.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5.H2 := by
  classical
  intro coloring sparse K η hη
  obtain ⟨N, hN⟩ := sparse K (η / 81) (by positivity)
  refine ⟨N, ?_⟩
  intro U hU P hPP hUP hnc hsize A hA
  let Valid := fun (i : Fin 4) (x : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    x ∈ L ∧ ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ line[ℝ, a, b] = L
  let Good := fun (i : Fin 4) (x : ℝ²) (s : Finset (AffineSubspace ℝ ℝ²)) =>
    s.card = 2 ∧ ∀ L ∈ s, Valid i x L
  let S := fun i => U.filter (fun x => ∃ s, Good i x s)
  have hex (i : Fin 4) (x : ℝ²) (hx : x ∈ S i) : ∃ s, Good i x s :=
    (Finset.mem_filter.mp hx).2
  let E := fun i x => if hx : x ∈ S i then (hex i x hx).choose else ∅
  have hE (i : Fin 4) (x : ℝ²) (hx : x ∈ S i) : Good i x (E i x) := by
    simpa [E, hx] using (hex i x hx).choose_spec
  have hB (i : Fin 4) : P i ⊆ Finset.univ.biUnion P :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hcap (i : Fin 4) (L : AffineSubspace ℝ ℝ²) :
      ((S i).filter (fun x => L ∈ E i x)).card ≤ 2 := by
    by_cases hh : ((S i).filter (fun x => L ∈ E i x)).Nonempty
    · obtain ⟨x, hx⟩ := hh
      obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, a, ha, b, hb, hab, he⟩ := (hE i x hxS).2 L hxL
      have hnc' := NonCollinearFor.subset
        (Finset.coe_subset.mpr (Finset.union_subset_union_right (s := U) (hB i))) hnc
      apply le_trans (Finset.card_le_card _) (anchor_line_cap_two (hUP i) hnc' ha hb hab)
      intro y hy
      obtain ⟨hyS, hyL⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyS).1,
        he.symm ▸ ((hE i y hyS).2 L hyL).1⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  choose color hc using fun i => coloring (S i) (E i) (fun x hx => (hE i x hx).1) (hcap i)
  have hw (L) (hL : L ∈ A) : ∃ p : Fin 4 → ℝ², Function.Injective p ∧
      ∀ i, p i ∈ S i ∧ p i ∈ L := by
    obtain ⟨_, p, hp, hwit⟩ := hA L hL
    refine ⟨p, hp, fun i => ?_⟩
    obtain ⟨hu, hl, a, ha, b, hb, c, hc', d, hd, hab, _, _, _, _, hcd, hne, h1, h2⟩ := hwit i
    refine ⟨Finset.mem_filter.mpr ⟨hu, ⟨{line[ℝ, a, b], line[ℝ, c, d]}, ?_, ?_⟩⟩, hl⟩
    · simp [hne]
    · intro M hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl
      · exact ⟨h1, a, ha, b, hb, hab, rfl⟩
      · exact ⟨h2, c, hc', d, hd, hcd, rfl⟩
  let X := fun (t : Fin 4 → Fin 3) i => (S i).filter (fun x => color i x = t i)
  let F := fun t => A.filter (fun L => ∃ p : Fin 4 → ℝ², Function.Injective p ∧
    ∀ i, p i ∈ X t i ∧ p i ∈ L)
  have cover : A ⊆ Finset.univ.biUnion F := by
    intro L hL
    obtain ⟨p, hp, hs⟩ := hw L hL
    exact Finset.mem_biUnion.mpr ⟨fun i => color i (p i), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hL, p, hp, fun i =>
        ⟨Finset.mem_filter.mpr ⟨(hs i).1, rfl⟩, (hs i).2⟩⟩⟩
  have bound (t : Fin 4 → Fin 3) : ((F t).card : ℝ) < η / 81 * (U.card : ℝ)^2 := by
    apply hN U hU P hPP hUP hnc hsize (X t) (fun i => (Finset.filter_subset ..).trans
      (Finset.filter_subset ..)) E
    · exact fun i x hx => hE i x (Finset.mem_filter.mp hx).1
    · intro i x hx y hy hxy
      obtain ⟨hxs, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hyc⟩ := Finset.mem_filter.mp hy
      exact hc i x hxs y hys hxy (hxc.trans hyc.symm)
    · exact fun L hL => ⟨(hA L (Finset.mem_filter.mp hL).1).1, (Finset.mem_filter.mp hL).2⟩
  have hcount : A.card ≤ ∑ t, (F t).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  calc (A.card : ℝ) ≤ ∑ t, ((F t).card : ℝ) := by exact_mod_cast hcount
    _ < ∑ _t : Fin 4 → Fin 3, η / 81 * (U.card : ℝ)^2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => bound t)
    _ = η * (U.card : ℝ)^2 := by simp; ring

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3
