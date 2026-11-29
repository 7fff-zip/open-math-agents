import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1

/-!
Group the joins between roles zero and one by the first witness anchor at
each endpoint. Each pair of anchors accounts for at most twelve times the
number of points in T as joins. If the line bound fails, at least
|T|/(48s) different pairs each support a dense bipartite graph. At fixed
grid size, the bipartite extremal theorem then supplies a grid in each.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- The finite bipartite extremal theorem at scale b. A positive-density edge
set between two parts of size at most 2b contains any fixed complete bipartite graph. -/
def H1 : Prop :=
  ∀ k d : ℕ, 0 < k → 0 < d → ∃ m : ℕ, ∀ b : ℕ, m ≤ b →
    ∀ X Y : Finset ℝ², X.card ≤ 2*b → Y.card ≤ 2*b →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ X ×ˢ Y → b^2 ≤ d*E.card →
    ∃ P ⊆ X, ∃ Q ⊆ Y, P.card = k ∧ Q.card = k ∧ P ×ˢ Q ⊆ E

/-- Rarity of pairs of anchors supporting a complete grid. The two sides of
the grid use the specified anchors in witness position zero, and every join
between the sides must be a line of the core. Individual grids are allowed. -/
def H2 : Prop :=
  ∀ s D : ℕ, 0 < s → 0 < D → ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ,
  ∀ T B : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16,
    (∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * (B.filter (fun a => c a = r)).card ^ 2) →
    ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ T \ B) →
    (∀ i, ∀ p ∈ U i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
        ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
      ∀ i : Fin 4, ∃ p ∈ U i, p ∈ L) →
    (∀ i : Fin 4, ∀ p ∈ U i, T.card ≤ (2*s)*(A.filter (fun L => p ∈ L)).card) →
    ∀ G : Finset (ℝ² × ℝ²), G ⊆ B ×ˢ B →
    (∀ z ∈ G, ∃ P ⊆ U 0, ∃ Q ⊆ U 1, P.card = k ∧ Q.card = k ∧
      (∀ p ∈ P, W p 0 = z.1) ∧ (∀ q ∈ Q, W q 0 = z.2) ∧
      ∀ p ∈ P, ∀ q ∈ Q, line[ℝ,p,q] ∈ A) → D * G.card < T.card

/-- If the total edge count is dense, many cells have at least n/(12s)
edges. Each cell carries at most 12n edges, and there are at most 3n cells. -/
lemma many_cells {α : Type*} (Z : Finset α) (load : α → ℕ) (n s : ℕ)
    (hn : 0 < n) (hZ : Z.card ≤ 3*n) (cap : ∀ z ∈ Z, load z ≤ 12*n)
    (mass : n^2 ≤ (2*s) * ∑ z ∈ Z, load z) :
    n ≤ (48*s) * (Z.filter (fun z => n ≤ (12*s)*load z)).card := by
  classical
  let G := Z.filter (fun z => n ≤ (12*s)*load z)
  have bound : ∀ z ∈ Z, (12*s)*load z ≤ n + (if z ∈ G then 144*s*n else 0) := by
    intro z hz
    by_cases h : z ∈ G
    · rw [if_pos h]
      have := Nat.mul_le_mul_left (12*s) (cap z hz)
      nlinarith only [this, Nat.zero_le n]
    · rw [if_neg h, add_zero]
      exact le_of_lt (Nat.lt_of_not_ge fun hge => h (Finset.mem_filter.mpr ⟨hz,hge⟩))
  have hg : Z.filter (fun z => z ∈ G) = G :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  have hsum := Finset.sum_le_sum bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, hg] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  change n ≤ 48*s*G.card
  apply Nat.le_of_mul_le_mul_right _ hn
  have h1 := Nat.mul_le_mul_right n hZ
  have h2 := Nat.mul_le_mul_left 6 mass
  nlinarith only [h1, h2, hsum]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1.H2 := by
  intro grid rare s hs
  obtain ⟨k,hk,N,hrare⟩ := rare s (48*s) hs (by positivity)
  obtain ⟨m,hm⟩ := grid k (36*s) hk (by positivity)
  refine ⟨max N (48*s^2*m^2+1), ?_⟩
  intro T B hN hnc hBT hbudget W hW c hbal U hU hrole A hA hdeg
  have hlarge := (le_max_right N (48*s^2*m^2+1)).trans hN
  have hn : 0 < T.card := by omega
  have hanchor : m ≤ B.card := by
    by_contra! h
    have hsmall := Finset.card_le_card (Finset.filter_subset (fun a => c a = (0 : Fin 16)) B)
    have hsq := Nat.pow_le_pow_left (hsmall.trans (Nat.le_of_lt h)) 2
    have := (hbal 0).trans (Nat.mul_le_mul_left (48*s^2) hsq)
    omega
  let E := ((U 0) ×ˢ (U 1)).filter (fun z => line[ℝ,z.1,z.2] ∈ A)
  have cover : A ⊆ E.image (fun z => line[ℝ,z.1,z.2]) := by
    intro L hL
    obtain ⟨p,hp,hpL⟩ := (hA L hL).2.2.2 0
    obtain ⟨q,hq,hqL⟩ := (hA L hL).2.2.2 1
    have hd := OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1.role_classes_disjoint hrole 0 1 (by decide)
    have hne : p ≠ q := fun e => Finset.disjoint_left.mp hd hp (e ▸ hq)
    have heq := OMA.R_Erdos101_erdos_101_R3_H2_R8.line_through (hA L hL).1 hpL hqL hne
    exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp,hq⟩, heq ▸ hL⟩, heq⟩
  let fibre (i : Fin 4) (a : ℝ²) := (U i).filter (fun p => W p 0 = a)
  have fibre_cap (i : Fin 4) (a : ℝ²) (ha : a ∈ B) : (fibre i a).card ≤ 2*B.card := by
    have h := OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1.role_class_card_le_two_pair_mul
      hnc hBT (Finset.singleton_subset_iff.mpr ha) (Finset.Subset.rfl : B ⊆ B)
      ((Finset.filter_subset _ (U i)).trans (hU i)) (V := fibre i a) (fun p hp => ?_)
    · simpa using h
    · obtain ⟨hpi, he⟩ := Finset.mem_filter.mp hp
      have hw := hW p (hU i hpi)
      exact ⟨W p 0, Finset.mem_singleton.mpr he, W p 1, hw.1 1, hw.2.1, hw.2.2.2.2.1⟩
  let key (z : ℝ² × ℝ²) := (W z.1 0, W z.2 0)
  let cell (z : ℝ² × ℝ²) := E.filter (fun e => key e = z)
  let Z := B ×ˢ B
  have maps : ∀ e ∈ E, key e ∈ Z := by
    intro e he
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    exact Finset.mem_product.mpr ⟨(hW _ (hU 0 hp)).1 0, (hW _ (hU 1 hq)).1 0⟩
  have total : E.card = ∑ z ∈ Z, (cell z).card := Finset.card_eq_sum_card_fiberwise maps
  have rect (z) : cell z ⊆ fibre 0 z.1 ×ˢ fibre 1 z.2 := by
    intro e he
    obtain ⟨heE, heq⟩ := Finset.mem_filter.mp he
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp heE).1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, congrArg Prod.fst heq⟩,
      Finset.mem_filter.mpr ⟨hq, congrArg Prod.snd heq⟩⟩
  have cap (z) (hz : z ∈ Z) : (cell z).card ≤ 12*T.card := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    have h := Finset.card_le_card (rect z)
    rw [Finset.card_product] at h
    have h' := h.trans (Nat.mul_le_mul (fibre_cap 0 _ ha) (fibre_cap 1 _ hb))
    nlinarith only [h', hbudget]
  let G := Z.filter (fun z => T.card ≤ (12*s)*(cell z).card)
  have small := hrare T B ((le_max_left _ _).trans hN) hnc hBT hbudget W hW c hbal U hU hrole
    A hA hdeg G (Finset.filter_subset _ _) (fun z hz => ?_)
  · by_contra! dense
    have hcount := (Finset.card_le_card cover).trans Finset.card_image_le
    have mass := dense.trans (Nat.mul_le_mul_left (2*s) hcount)
    rw [total] at mass
    have hzcard : Z.card ≤ 3*T.card := by simpa [Z, pow_two] using hbudget
    exact (Nat.not_le_of_gt small) (many_cells Z _ _ _ hn hzcard cap mass)
  · obtain ⟨hzZ, heavy⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hzZ
    have edense : B.card^2 ≤ (36*s)*(cell z).card := by nlinarith only [hbudget,heavy]
    obtain ⟨P,hP,Q,hQ,hPk,hQk,hPQ⟩ := hm B.card hanchor _ _ (fibre_cap 0 _ ha)
      (fibre_cap 1 _ hb) (cell z) (rect z) edense
    refine ⟨P, hP.trans (Finset.filter_subset _ _), Q, hQ.trans (Finset.filter_subset _ _),
      hPk, hQk, fun p hp => (Finset.mem_filter.mp (hP hp)).2,
      fun q hq => (Finset.mem_filter.mp (hQ hq)).2, ?_⟩
    intro p hp q hq
    have he : (p,q) ∈ cell z := hPQ (Finset.mem_product.mpr ⟨hp,hq⟩)
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R1
