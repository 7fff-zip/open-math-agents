import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1

/-!
For densities below the pair-packing threshold, pass to a dual line arrangement.
Choose four bins from a partition into consecutive slope ranges with many transversal crossings, then retain
a subfamily in which every line still has many such crossings. The geometric
question is whether every sufficiently large arrangement of this kind must
have a line with few transversal crossings.
-/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1

open EuclideanGeometry
open scoped Classical

/-- After a generic shear, dualize each point to a graph y = mx + b.
Each selected primal line supplies a distinct fourfold intersection. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
    (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
    (∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ∃ t u : ℝ, 0 < t ∧ t < u ∧ u < 1 ∧
        q.2.1 = (1 - t) • q.1 + t • q.2.2.2 ∧ q.2.2.1 = (1 - u) • q.1 + u • q.2.2.2) →
    (∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
        {r.1, r.2.1, r.2.2.1, r.2.2.2}).card → q = r) →
    ∃ L P : Finset (ℝ × ℝ), L.card = S.card ∧ P.card = Q.card ∧
      Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) ∧
      (∀ z : ℝ × ℝ, (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card ≤ 4) ∧
      ∀ z ∈ P, (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card = 4

/-- Split the ordered vertices into equal-sized consecutive bins. A block with
two vertices in one bin consumes a pair internal to that bin. Of the surviving
blocks choose the densest pattern of four bins, then peel low-degree vertices. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (α β : Type) [DecidableEq α] (L : Finset α) (P : Finset β)
      (key : α → ℝ) (B : β → Finset α),
      M ≤ L.card → Set.InjOn key (L : Set α) → η * (L.card : ℝ) ^ 2 ≤ P.card →
      (∀ p ∈ P, B p ⊆ L ∧ (B p).card = 4) →
      (∀ p ∈ P, ∀ q ∈ P, 2 ≤ (B p ∩ B q).card → p = q) →
      ∃ (A : Fin 4 → Finset α) (V : Finset β), V ⊆ P ∧ V.Nonempty ∧
        (∀ i, A i ⊆ L) ∧
        (∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, key a < key b) ∧
        (∀ p ∈ V, ∀ i, ∃ a ∈ A i, a ∈ B p) ∧
        ∀ i, ∀ a ∈ A i, δ * (L.card : ℝ) ≤ (V.filter (fun p => a ∈ B p)).card

/-- A fourfold crossing is now transversal to four strictly ordered slope
ranges. In any nonempty set of such crossings some participating family
contains a line with few of the crossings, measured against the ambient size. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (L V : Finset (ℝ × ℝ)) (A : Fin 4 → Finset (ℝ × ℝ)),
    N ≤ L.card → V.Nonempty → Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) →
    (∀ z : ℝ × ℝ, (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card ≤ 4) →
    (∀ i, A i ⊆ L) →
    (∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a.1 < b.1) →
    (∀ z ∈ V, ∀ i, ∃ l ∈ A i, z.2 = l.1 * z.1 + l.2) →
    ∃ i, ∃ l ∈ A i, ((V.filter (fun z => z.2 = l.1 * z.1 + l.2)).card : ℝ) <
      δ * (L.card : ℝ)

lemma unique_crossing (L : Finset (ℝ × ℝ)) (hs : Set.InjOn Prod.fst (L : Set (ℝ × ℝ)))
    (p q : ℝ × ℝ)
    (h : 2 ≤ ((L.filter (fun l => p.2 = l.1 * p.1 + l.2)) ∩
      (L.filter (fun l => q.2 = l.1 * q.1 + l.2))).card) : p = q := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  rcases Finset.mem_inter.mp ha with ⟨ha₁, ha₂⟩
  rcases Finset.mem_inter.mp hb with ⟨hb₁, hb₂⟩
  obtain ⟨haL, hap⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨hbL, hbp⟩ := Finset.mem_filter.mp hb₁
  have haq := (Finset.mem_filter.mp ha₂).2
  have hbq := (Finset.mem_filter.mp hb₂).2
  have hdiff : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun e => hab (hs haL hbL e))
  have hprod : (a.1 - b.1) * (p.1 - q.1) = 0 := by
    linarith only [hap, hbp, haq, hbq]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdiff)
  exact Prod.ext hx (by rw [hap, haq, hx])

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R12_H2_R1.H3 := by
  intro dualize extract sparse η c hη _
  by_cases hlarge : 1 / 12 ≤ η
  · refine ⟨1, ?_⟩
    intro S Q W D hsize χ deg _ _ _ _ _ hpack _ _ _ _ _ _ _ _ _
    have hlt : 12 * Q.card < S.card ^ 2 := by
      rw [pow_two]
      exact hpack.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hsize)
    have hr : 12 * (Q.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast hlt
    calc
      (Q.card : ℝ) < 1 / 12 * (S.card : ℝ) ^ 2 := by linarith
      _ ≤ η * (S.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)
  obtain ⟨δ, hδ, M, hM⟩ := extract η hη (lt_of_not_ge hlarge)
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro S Q W D hsize χ deg hfive _ hord hpair _ _ _ _ _ _ _ _ _ _ _
  by_contra! hdense
  obtain ⟨L, P, hL, hP, hs, hcap, hfour⟩ := dualize S Q hfive hord hpair
  let B (p : ℝ × ℝ) := L.filter (fun l => p.2 = l.1 * p.1 + l.2)
  have hsize' : max M N ≤ L.card := hL.symm ▸ hsize
  obtain ⟨A, V, _, hv, hsub, hsep, hmeet, hdeg⟩ :=
    hM _ _ L P Prod.fst B ((le_max_left ..).trans hsize') hs (by simpa [hL, hP] using hdense)
      (fun p hp => ⟨Finset.filter_subset .., hfour p hp⟩)
      (fun p _ q _ => unique_crossing L hs p q)
  obtain ⟨i, l, hl, hlight⟩ := hN L V A ((le_max_right ..).trans hsize') hv hs hcap hsub hsep
    (by
      intro z hz i
      obtain ⟨l, hl, hi⟩ := hmeet z hz i
      exact ⟨l, hl, (Finset.mem_filter.mp hi).2⟩)
  have heavy := hdeg i l hl
  simp only [B, Finset.mem_filter, hsub i hl, true_and] at heavy
  exact (not_lt_of_ge heavy) hlight

end OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1
