import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R19.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R19.H2.R3 (PR 68018).
-- Rainbow tripartition by averaging over all colourings chi : S -> Fin 3.
-- For an ordered triple (a, b, c) of distinct points of S, exactly 3^(|S| - 3) colourings give
-- a, b, c the colours 0, 1, 2 (Fintype.piFinset count). Every T in H has at least 6 orderings
-- (a, b, c) in S^3 with {a, b, c} = T. Summing, the colourings together see
-- at least 6 |H| 3^(|S| - 3) = (2/9) |H| 3^|S| triples (a, b, c) in A x B x C with {a, b, c} in H,
-- where A, B, C are the three colour classes, so some colouring has 9 * count >= 2 |H|.
-- The general statement is proved for any type with decidable equality and then specialised.

namespace Desk2R68018H1

open Finset

lemma card_filter_three {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (univ.filter (fun χ : ι → Fin 3 => χ i = 0 ∧ χ j = 1 ∧ χ k = 2)).card =
      3 ^ (Fintype.card ι - 3) := by
  let t : ι → Finset (Fin 3) := fun x =>
    if x = i then {0} else if x = j then {1} else if x = k then {2} else univ
  have hset : univ.filter (fun χ : ι → Fin 3 => χ i = 0 ∧ χ j = 1 ∧ χ k = 2) =
      Fintype.piFinset t := by
    ext χ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨h0, h1, h2⟩ x
      by_cases hxi : x = i
      · subst hxi; simp [h0]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi, h1]
        · by_cases hxk : x = k
          · subst hxk; simp [hxi, hxj, h2]
          · simp [hxi, hxj, hxk]
    · intro h
      have h0 := h i
      have h1 := h j
      have h2 := h k
      simp [Ne.symm hij, Ne.symm hik, Ne.symm hjk] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
  rw [hset, Fintype.card_piFinset]
  have hc : ∀ x, (t x).card = if x ∈ ({i, j, k} : Finset ι) then 1 else 3 := by
    intro x
    by_cases hxi : x = i
    · subst hxi; simp [t]
    · by_cases hxj : x = j
      · subst hxj; simp [t, hxi]
      · by_cases hxk : x = k
        · subst hxk; simp [t, hxi, hxj]
        · simp [t, hxi, hxj, hxk]
  simp_rw [hc]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcomp : univ.filter (fun x => x ∉ ({i, j, k} : Finset ι)) = ({i, j, k} : Finset ι)ᶜ := by
    ext x; simp
  rw [hcomp, card_compl, Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩]

lemma distinct_of_card_three {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := Finset.card_le_two (a := a) (b := c)
    simp at h
    omega
  · have := Finset.card_le_two (a := a) (b := b)
    rw [Finset.pair_comm] at this
    simp at h
    omega
  · have := Finset.card_le_two (a := a) (b := b)
    simp at h
    omega

lemma triple_eq_of_perm {α : Type*} [DecidableEq α] {x y z : α} (t : α × α × α)
    (ht : t = (x, y, z) ∨ t = (x, z, y) ∨ t = (y, x, z) ∨ t = (y, z, x) ∨ t = (z, x, y) ∨
      t = (z, y, x)) :
    ({t.1, t.2.1, t.2.2} : Finset α) = {x, y, z} := by
  apply Finset.ext
  intro w
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert, mem_singleton] <;> tauto

lemma mem_of_perm {α : Type*} {S : Finset α} {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (t : α × α × α)
    (ht : t = (x, y, z) ∨ t = (x, z, y) ∨ t = (y, x, z) ∨ t = (y, z, x) ∨ t = (z, x, y) ∨
      t = (z, y, x)) :
    t ∈ S ×ˢ S ×ˢ S := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_product.mpr ⟨by assumption, mem_product.mpr ⟨by assumption, by assumption⟩⟩

lemma six_le_fiber {α : Type*} [DecidableEq α] (S : Finset α) (H : Finset (Finset α))
    (hH : H ⊆ S.powersetCard 3) (T : Finset α) (hT : T ∈ H) :
    6 ≤ (((S ×ˢ S ×ˢ S).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset α) ∈ H)).filter
      (fun t => ({t.1, t.2.1, t.2.2} : Finset α) = T)).card := by
  have hT' := hH hT
  rw [mem_powersetCard] at hT'
  obtain ⟨hTS, hTc⟩ := hT'
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hTc
  have hx : x ∈ S := hTS (by simp)
  have hy : y ∈ S := hTS (by simp)
  have hz : z ∈ S := hTS (by simp)
  have hsix : ({(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} :
      Finset (α × α × α)).card = 6 := by
    simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  rw [← hsix]
  apply card_le_card
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  have key := triple_eq_of_perm t ht
  rw [mem_filter, mem_filter, key]
  exact ⟨⟨mem_of_perm hx hy hz t ht, hT⟩, rfl⟩

theorem rainbow_tripartition {α : Type*} [DecidableEq α] (S : Finset α)
    (H : Finset (Finset α)) (hH : H ⊆ S.powersetCard 3) :
    ∃ (A B C : Finset α), A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ A ∪ B ∪ C = S ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      2 * H.card ≤
        9 * ((A ×ˢ B ×ˢ C).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset α) ∈ H)).card := by
  let col : (S → Fin 3) → α → Fin 3 := fun χ x => if h : x ∈ S then χ ⟨x, h⟩ else 0
  let A : (S → Fin 3) → Finset α := fun χ => S.filter (fun x => col χ x = 0)
  let B : (S → Fin 3) → Finset α := fun χ => S.filter (fun x => col χ x = 1)
  let C : (S → Fin 3) → Finset α := fun χ => S.filter (fun x => col χ x = 2)
  let O := (S ×ˢ S ×ˢ S).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset α) ∈ H)
  let r : (S → Fin 3) → ℕ := fun χ =>
    ((A χ ×ˢ B χ ×ˢ C χ).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset α) ∈ H)).card
  have hr : ∀ χ, r χ =
      (O.filter (fun t => col χ t.1 = 0 ∧ col χ t.2.1 = 1 ∧ col χ t.2.2 = 2)).card := by
    intro χ
    simp only [r]
    congr 1
    ext t
    simp only [A, B, C, O, mem_filter, mem_product]
    tauto
  have hcount : ∀ t ∈ O, (univ.filter (fun χ : S → Fin 3 =>
      col χ t.1 = 0 ∧ col χ t.2.1 = 1 ∧ col χ t.2.2 = 2)).card = 3 ^ (S.card - 3) := by
    intro t ht
    simp only [O, mem_filter, mem_product] at ht
    obtain ⟨⟨ha, hb, hc⟩, hT⟩ := ht
    have hT3 := (mem_powersetCard.mp (hH hT)).2
    obtain ⟨hab, hac, hbc⟩ := distinct_of_card_three hT3
    have hf : (univ.filter (fun χ : S → Fin 3 =>
        col χ t.1 = 0 ∧ col χ t.2.1 = 1 ∧ col χ t.2.2 = 2)) =
        univ.filter (fun χ : S → Fin 3 =>
          χ ⟨t.1, ha⟩ = 0 ∧ χ ⟨t.2.1, hb⟩ = 1 ∧ χ ⟨t.2.2, hc⟩ = 2) := by
      ext χ
      simp only [col, mem_filter, mem_univ, true_and, dif_pos ha, dif_pos hb, dif_pos hc]
    rw [hf, card_filter_three, Fintype.card_coe]
    · exact fun h => hab (congrArg Subtype.val h)
    · exact fun h => hac (congrArg Subtype.val h)
    · exact fun h => hbc (congrArg Subtype.val h)
  have hsum : ∑ χ : S → Fin 3, r χ = O.card * 3 ^ (S.card - 3) := by
    simp only [hr, card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun t ht => by rw [← card_filter])]
    rw [Finset.sum_congr rfl hcount, sum_const, smul_eq_mul]
  have hO : 6 * H.card ≤ O.card := by
    rw [card_eq_sum_card_fiberwise (f := fun t : α × α × α => ({t.1, t.2.1, t.2.2} : Finset α))
      (s := O) (t := H) (fun t ht => (mem_filter.mp ht).2)]
    calc 6 * H.card = ∑ _T ∈ H, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum (fun T hT => six_le_fiber S H hH T hT)
  have hmain : ∑ _χ : S → Fin 3, 2 * H.card ≤ ∑ χ : S → Fin 3, 9 * r χ := by
    rw [show ∑ χ : S → Fin 3, 9 * r χ = 9 * ∑ χ : S → Fin 3, r χ from (mul_sum _ _ _).symm,
      hsum, sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨T, hT⟩ := card_pos.mp hpos
      have hT' := mem_powersetCard.mp (hH hT)
      have h3 : 3 ≤ S.card := hT'.2 ▸ card_le_card hT'.1
      have hp : 3 ^ S.card = 3 ^ (S.card - 3) * 27 := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel h3]
      rw [hp]
      calc 3 ^ (S.card - 3) * 27 * (2 * H.card) = 9 * ((6 * H.card) * 3 ^ (S.card - 3)) := by ring
        _ ≤ 9 * (O.card * 3 ^ (S.card - 3)) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ hO)
  obtain ⟨χ, -, hχ⟩ := exists_le_of_sum_le univ_nonempty hmain
  have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  refine ⟨A χ, B χ, C χ, filter_subset _ _, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_, ?_, hχ⟩
  · ext x
    simp only [A, B, C, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
    · intro h
      rcases hv (col χ x) with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨h, h0⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
  · exact disjoint_filter.mpr (fun x _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide))
  · exact disjoint_filter.mpr (fun x _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide))
  · exact disjoint_filter.mpr (fun x _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide))

end Desk2R68018H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3.H1 := by
  intro S H hH
  exact Desk2R68018H1.rainbow_tripartition S H hH
