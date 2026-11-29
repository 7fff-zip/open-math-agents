import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
Dense generated triples use three unordered pairs per line.
The anchor secants have at most two off-anchor slots, and every
generated point consumes at least two slots. This gives the strict
necessary inequality 24 rho < C^2.

The remaining configurations contain a dense subfamily of lines with
exactly three or exactly four points. These are separate inverse
incidence questions. The capacity argument uses the double-counting
method of the merged reduction Erdos101.erdos_101.R3.H2.R9.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
theorem mem_onLine {S : Finset ℝ²} {L : (AffineSubspace ℝ ℝ²)} {p : ℝ²} :
    p ∈ (fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) S L ↔ p ∈ S ∧ p ∈ L := Finset.mem_filter

theorem span_of_pair (p q : ℝ²) : (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) {p, q} = line[ℝ, p, q] := by
  simp only [Finset.coe_insert, Finset.coe_singleton]

theorem span_contains {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) : p ∈ (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) S :=
  mem_affineSpan ℝ (show p ∈ (S : Set ℝ²) from hp)

/-- Each anchor secant contains the distinct pair that determines it. -/
theorem secant_pair {S : Finset ℝ²} {L : (AffineSubspace ℝ ℝ²)} (hL : L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[ℝ, p, q] := by
  obtain ⟨pair, hm, span⟩ := Finset.mem_image.mp hL
  obtain ⟨sub, count⟩ := Finset.mem_powersetCard.mp hm
  obtain ⟨p, q, ne, rfl⟩ := Finset.card_eq_two.mp count
  have shape : line[ℝ, p, q] = L := (span_of_pair p q).symm.trans span
  exact ⟨p, sub (by simp), q, sub (by simp), ne, shape.symm⟩

theorem pair_is_secant {S : Finset ℝ²} {p q : ℝ²}
    (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) : line[ℝ, p, q] ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) S := by
  refine Finset.mem_image.mpr ⟨{p,q}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair ne⟩, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  · exact span_of_pair p q

private theorem pair_fiber {S : Finset ℝ²} {L : (AffineSubspace ℝ ℝ²)}
    (line : ∃ a b : ℝ², L = line[ℝ, a, b]) :
    (S.powersetCard 2).filter (fun pair => (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) pair = L) = ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) S L).powersetCard 2 := by
  ext pair
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨sub, two⟩, eq⟩
    exact ⟨fun p hp => mem_onLine.mpr ⟨sub hp, eq ▸ span_contains hp⟩, two⟩
  · rintro ⟨sub, two⟩
    refine ⟨⟨fun p hp => (mem_onLine.mp (sub hp)).1, two⟩, ?_⟩
    obtain ⟨p, q, ne, rfl⟩ := Finset.card_eq_two.mp two
    have pl := (mem_onLine.mp (sub (by simp : p ∈ ({p, q} : Finset ℝ²)))).2
    have ql := (mem_onLine.mp (sub (by simp : q ∈ ({p, q} : Finset ℝ²)))).2
    obtain ⟨a, b, rfl⟩ := line
    rw [span_of_pair]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql ne

/-- A family of distinct lines uses at most the number of unordered pairs of S. -/
theorem pair_budget {S : Finset ℝ²} {K : Finset (AffineSubspace ℝ ℝ²)}
    (line : ∀ L ∈ K, ∃ a b : ℝ², L = line[ℝ, a, b]) :
    ∑ L ∈ K, ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) S L).card.choose 2 ≤ S.card.choose 2 := by
  calc
    _ = ∑ L ∈ K, ((S.powersetCard 2).filter (fun pair => (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) pair = L)).card := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber (line L hL), Finset.card_powersetCard]
    _ = ((S.powersetCard 2).filter (fun pair => (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) pair ∈ K)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (S.powersetCard 2).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_powersetCard _ _

/-- Every unordered pair of anchors occurs in exactly one anchor-secant fiber. -/
theorem exact_anchor_pairs (B : Finset ℝ²) :
    ∑ L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B, ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card.choose 2 = B.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  calc
    _ = ∑ L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B, ((B.powersetCard 2).filter (fun pair => (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) pair = L)).card := by
      apply Finset.sum_congr rfl
      intro L hL
      obtain ⟨p, _, q, _, _, line⟩ := secant_pair hL
      rw [pair_fiber ⟨p,q,line⟩, Finset.card_powersetCard]
    _ = _ := (Finset.card_eq_sum_card_image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²)) (B.powersetCard 2)).symm

/-- The no-five hypothesis caps the number of selected points on every affine line. -/
theorem line_load {W : Finset ℝ²} (no5 : NonCollinearFor 5 (W : Set ℝ²))
    {L : (AffineSubspace ℝ ℝ²)} (line : ∃ a b : ℝ², L = line[ℝ, a, b]) :
    ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card ≤ 4 := by
  obtain ⟨a, b, rfl⟩ := line
  by_contra! h
  obtain ⟨X, sub, count⟩ := Finset.exists_subset_card_eq h
  apply no5 (X : Set ℝ²) (fun p hp => (mem_onLine.mp (sub hp)).1) X.finite_toSet (by simpa using count)
  have col : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨t, h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨t, by rw [← h, AffineMap.lineMap_apply]⟩
  exact col.subset (fun p hp => (mem_onLine.mp (sub hp)).2)

theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

theorem generated_subset (W B : Finset ℝ²) : (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B ⊆ W \ B :=
  Finset.filter_subset _ _

/-- Two different anchor secants through a nonanchor place it in the generated support. -/
theorem mem_generated {W B : Finset ℝ²} {p a b c d : ℝ²}
    (hp : p ∈ W \ B) (aB : a ∈ B) (bB : b ∈ B) (cB : c ∈ B) (dB : d ∈ B)
    (non : line[ℝ, a, b] ≠ line[ℝ, c, d]) (one : p ∈ line[ℝ, a, b])
    (two : p ∈ line[ℝ, c, d]) : p ∈ (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B := by
  have ne_of_outside {x y : ℝ²} (hx : x ∈ B) (h : p ∈ line[ℝ, x, y]) : x ≠ y := by
    rintro rfl
    have eq : p = x := by simpa [AffineSubspace.mem_affineSpan_singleton] using h
    exact (Finset.mem_sdiff.mp hp).2 (eq.symm ▸ hx)
  apply Finset.mem_filter.mpr
  refine ⟨hp, ?_⟩
  calc
    2 = ({line[ℝ, a, b], line[ℝ, c, d]} : Finset (AffineSubspace ℝ ℝ²)).card := (Finset.card_pair non).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨pair_is_secant aB bB (ne_of_outside aB one), one⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨pair_is_secant cB dB (ne_of_outside cB two), two⟩)⟩)

private theorem anchors_at_least_two {B : Finset ℝ²} {L : (AffineSubspace ℝ ℝ²)} (hL : L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B) :
    2 ≤ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card := by
  obtain ⟨p,hp,q,hq,ne,rfl⟩ := secant_pair hL
  calc
    2 = ({p,q} : Finset ℝ²).card := (Finset.card_pair ne).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨mem_onLine.mpr ⟨hp,left_mem_affineSpan_pair ..⟩,
        Finset.singleton_subset_iff.mpr (mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair ..⟩)⟩)

private theorem combined_load {W B : Finset ℝ²} (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set ℝ²)) {L : (AffineSubspace ℝ ℝ²)} (hL : L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B) :
    ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card + ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) L).card ≤ 4 := by
  have disjoint : Disjoint ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L) ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) L) := by
    apply Finset.disjoint_left.mpr
    intro p ha hg
    exact (Finset.mem_sdiff.mp (generated_subset W B (mem_onLine.mp hg).1)).2 (mem_onLine.mp ha).1
  have all : (fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L ∪ (fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) L ⊆ (fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha | hg
    · exact mem_onLine.mpr ⟨sub (mem_onLine.mp ha).1,(mem_onLine.mp ha).2⟩
    · exact mem_onLine.mpr ⟨(Finset.mem_sdiff.mp (generated_subset W B (mem_onLine.mp hg).1)).1,
        (mem_onLine.mp hg).2⟩
  obtain ⟨p, _, q, _, _, shape⟩ := secant_pair hL
  have cap := line_load no5 ⟨p, q, shape⟩
  rw [← Finset.card_union_of_disjoint disjoint]
  exact (Finset.card_le_card all).trans cap

private theorem incidences {W B : Finset ℝ²} :
    2 * ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B).card ≤ ∑ L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B, ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) L).card := by
  let D := (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B
  let K := (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B
  calc
    _ = ∑ _p ∈ D, 2 := by simp [D, mul_comm]
    _ ≤ ∑ p ∈ D, (K.filter (fun L => p ∈ L)).card :=
      Finset.sum_le_sum fun _ hp => (Finset.mem_filter.mp hp).2
    _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : ℝ²) (L : (AffineSubspace ℝ ℝ²)) => p ∈ L)


private theorem weighted_capacity {b d : ℕ} (b2 : 2 ≤ b) (hd : b + d ≤ 4) :
    (fun (b : ℕ) => if b = 3 then 5 else if b = 4 then 12 else 0) b + d ≤ 2 * b.choose 2 := by
  have b4 : b ≤ 4 := by omega
  interval_cases b <;> norm_num [Nat.choose] <;> omega

/-- Three-anchor and four-anchor secants cost five and twelve incidence slots. -/
theorem weighted_anchor_capacity {W B : Finset ℝ²} (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set ℝ²)) :
    2 * ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B).card + ∑ L ∈ (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B, (fun (b : ℕ) => if b = 3 then 5 else if b = 4 then 12 else 0) ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card ≤
      2 * B.card.choose 2 := by
  let D := (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B
  let K := (fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B
  calc
    _ ≤ (∑ L ∈ K, ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) D L).card) + ∑ L ∈ K, (fun (b : ℕ) => if b = 3 then 5 else if b = 4 then 12 else 0) ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card :=
      Nat.add_le_add_right incidences _
    _ = ∑ L ∈ K, ((fun (b : ℕ) => if b = 3 then 5 else if b = 4 then 12 else 0) ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card + ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) D L).card) := by
      rw [Finset.sum_add_distrib, add_comm]
    _ ≤ ∑ L ∈ K, 2 * ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) B L).card.choose 2 := Finset.sum_le_sum fun L hL =>
      weighted_capacity (anchors_at_least_two hL) (combined_load sub no5 hL)
    _ = _ := by rw [← Finset.mul_sum, exact_anchor_pairs]

/-- Three distinct supported points yield three distinct unordered pairs on a line. -/
theorem triple_on_line {D : Finset ℝ²} {p q r : ℝ²} {L : (AffineSubspace ℝ ℝ²)}
    (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (shape : L = line[ℝ, p, q]) (rl : r ∈ L) : 3 ≤ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) D L).card := by
  have pl : p ∈ L := shape.symm ▸ left_mem_affineSpan_pair ℝ p q
  have ql : q ∈ L := shape.symm ▸ right_mem_affineSpan_pair ℝ p q
  have three : ({p,q,r} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [pq,pr]), Finset.card_pair qr]
  rw [← three]
  apply Finset.card_le_card
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨mem_onLine.mpr ⟨hp,pl⟩,mem_onLine.mpr ⟨hq,ql⟩,mem_onLine.mpr ⟨hr,rl⟩⟩

/-- A dense family of generated triples forces a strict lower bound on the anchor budget. -/
theorem strict_density {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {C : ℕ} {ρ : ℝ}
    (wpos : 0 < W.card) (bpos : 0 < B.card) (sub : B ⊆ W)
    (no5 : NonCollinearFor 5 (W : Set ℝ²))
    (budget : (B.card : ℝ)^2 ≤ (C : ℝ) * W.card)
    (dense : ρ * (W.card : ℝ)^2 ≤ A.card)
    (lines : ∀ L ∈ A, ∃ p q : ℝ², L = line[ℝ,p,q])
    (rich : ∀ L ∈ A, 3 ≤ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) L).card) :
    24 * ρ < (C : ℝ)^2 := by
  let D := (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B
  have upper := weighted_anchor_capacity sub no5
  have dc : D.card ≤ B.card.choose 2 := by change 2 * D.card + _ ≤ _ at upper; omega
  have pair : 3 * A.card ≤ D.card.choose 2 := calc
    _ = ∑ _L ∈ A, 3 := by simp [mul_comm]
    _ ≤ ∑ L ∈ A, ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) D L).card.choose 2 := Finset.sum_le_sum fun L hL =>
      (show 3 = Nat.choose 3 2 by decide) ▸ Nat.choose_le_choose 2 (rich L hL)
    _ ≤ _ := pair_budget (S := D) lines
  have anchors : (2 : ℝ) * (B.card.choose 2 : ℝ) + B.card = (B.card : ℝ)^2 := by
    exact_mod_cast twice_choose_two B.card
  have support : (2 : ℝ) * (D.card.choose 2 : ℝ) + D.card = (D.card : ℝ)^2 := by
    exact_mod_cast twice_choose_two D.card
  have dcR : (D.card : ℝ) ≤ (B.card.choose 2 : ℝ) := by exact_mod_cast dc
  have bposR : (0 : ℝ) < B.card := by exact_mod_cast bpos
  have smaller : (2 : ℝ) * D.card < (C : ℝ) * W.card := calc
    _ ≤ (B.card : ℝ)^2 - B.card := by linarith
    _ < (B.card : ℝ)^2 := sub_lt_self _ bposR
    _ ≤ _ := budget
  have sq : ((2 : ℝ) * D.card)^2 < ((C : ℝ) * W.card)^2 := by
    apply sq_lt_sq' _ smaller
    linarith [Nat.cast_nonneg (α := ℝ) D.card]
  have pairR : (3 : ℝ) * A.card ≤ (D.card.choose 2 : ℝ) := by exact_mod_cast pair
  have wposR : (0 : ℝ) < W.card := by exact_mod_cast wpos
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos wposR)).mp
  calc
    _ = 24 * (ρ * (W.card : ℝ)^2) := by ring
    _ ≤ 24 * A.card := mul_le_mul_of_nonneg_left dense (by norm_num)
    _ ≤ ((2 : ℝ) * D.card)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D.card]
    _ < ((C : ℝ) * W.card)^2 := sq
    _ = _ := by ring

/-- Every dense family of triples retains at least half its density in one footprint size. -/
theorem three_or_four {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {ρ : ℝ}
    (no5 : NonCollinearFor 5 (W : Set ℝ²))
    (dense : ρ * (W.card : ℝ)^2 ≤ A.card)
    (lines : ∀ L ∈ A, ∃ p q : ℝ², L = line[ℝ,p,q])
    (rich : ∀ L ∈ A, 3 ≤ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card) :
    (ρ * (W.card : ℝ)^2 ≤ 2 * ((A.filter (fun L => ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card = 3)).card : ℝ)) ∨
    (ρ * (W.card : ℝ)^2 ≤ 2 * ((A.filter (fun L => ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card = 4)).card : ℝ)) := by
  let A3 := A.filter (fun L => ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card = 3)
  let A4 := A.filter (fun L => ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card = 4)
  have disj : Disjoint A3 A4 := by
    apply Finset.disjoint_left.mpr
    intro L three four
    have t := (Finset.mem_filter.mp three).2
    have f := (Finset.mem_filter.mp four).2
    omega
  have cover : A3 ∪ A4 = A := by
    ext L
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro h
      have low := rich L h
      have high := line_load no5 (lines L h)
      rcases (show ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card = 3 ∨ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card = 4 by omega) with t | f
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,t⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h,f⟩))
  have parts : (A3.card : ℝ) + A4.card = A.card := by
    exact_mod_cast ((Finset.card_union_of_disjoint disj).symm.trans (congrArg Finset.card cover))
  change ρ * (W.card : ℝ)^2 ≤ 2 * A3.card ∨ ρ * (W.card : ℝ)^2 ≤ 2 * A4.card
  by_contra! contradict
  linarith [contradict.1,contradict.2]

private theorem supported_triples {W B : Finset ℝ²} {A2 : Finset (AffineSubspace ℝ ℝ²)}
    (witness :
      ∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) :
    (∀ L ∈ A2, ∃ p q : ℝ², L = line[ℝ, p, q]) ∧
    (∀ L ∈ A2, 3 ≤ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) ((fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) L).card) ∧
    (∀ L ∈ A2, 3 ≤ ((fun (S : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) => S.filter (fun p => p ∈ L)) W L).card) := by
  have triple (L : (AffineSubspace ℝ ℝ²)) (hL : L ∈ A2) :
      ∃ p q r : ℝ², p ∈ (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B ∧ q ∈ (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B ∧ r ∈ (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ L = line[ℝ, p, q] ∧ r ∈ L := by
    obtain ⟨_, p,hp,q,hq,r,hr,pq,pr,qr,shape,rl,
      a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,sub,_,ne₁,p₁,p₂,ne₂,q₁,q₂,ne₃,r₁,r₂⟩ :=
      witness L hL
    have pp := mem_generated hp (sub (by simp : a₁ ∈ _)) (sub (by simp : b₁ ∈ _))
      (sub (by simp : c₁ ∈ _)) (sub (by simp : d₁ ∈ _)) ne₁ p₁ p₂
    have qq := mem_generated hq (sub (by simp : a₂ ∈ _)) (sub (by simp : b₂ ∈ _))
      (sub (by simp : c₂ ∈ _)) (sub (by simp : d₂ ∈ _)) ne₂ q₁ q₂
    have rr := mem_generated hr (sub (by simp : a₃ ∈ _)) (sub (by simp : b₃ ∈ _))
      (sub (by simp : c₃ ∈ _)) (sub (by simp : d₃ ∈ _)) ne₃ r₁ r₂
    exact ⟨p,q,r,pp,qq,rr,pq,pr,qr,shape,rl⟩
  refine ⟨?_,?_,?_⟩ <;> intro L hL
  · obtain ⟨p,q,r,_,_,_,_,_,_,shape,_⟩ := triple L hL
    exact ⟨p,q,shape⟩
  · obtain ⟨p,q,r,pp,qq,rr,pq,pr,qr,shape,rl⟩ := triple L hL
    exact triple_on_line pp qq rr pq pr qr shape rl
  · obtain ⟨p,q,r,pp,qq,rr,pq,pr,qr,shape,rl⟩ := triple L hL
    have included {x : ℝ²} (h : x ∈ (fun (W B : Finset ℝ²) => (W \ B).filter (fun p => 2 ≤ (((fun (S : Finset ℝ²) => (S.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))) B).filter (fun L => p ∈ L)).card)) W B) : x ∈ W :=
      (Finset.mem_sdiff.mp (generated_subset W B h)).1
    exact triple_on_line (included pp) (included qq) (included rr) pq pr qr shape rl

/-- A dense subfamily consists of lines containing exactly 3 points of W. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → 24 * ρ < (C : ℝ)^2 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ρ * (W.card : ℝ) ≤ U1.card → ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
  3 * U1.card ≤ W.card →
  ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
    (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  ρ * (W.card : ℝ)^2 ≤ 2 * ((A2.filter (fun L => (W.filter (fun p => p ∈ L)).card = 3)).card : ℝ) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- A dense subfamily consists of lines containing exactly 4 points of W. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → 24 * ρ < (C : ℝ)^2 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ρ * (W.card : ℝ) ≤ U1.card → ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
  3 * U1.card ≤ W.card →
  ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
    (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  ρ * (W.card : ℝ)^2 ≤ 2 * ((A2.filter (fun L => (W.filter (fun p => p ∈ L)).card = 4)).card : ℝ) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1.H1 := by
  intro h₁ h₂ C cpos ρ rp rmax
  by_cases threshold : 24 * ρ < (C : ℝ)^2
  · obtain ⟨d₁,c₁,c₁pos,N₁,one⟩ := h₁ C cpos ρ rp rmax threshold
    obtain ⟨d₂,c₂,c₂pos,N₂,two⟩ := h₂ C cpos ρ rp rmax threshold
    refine ⟨max d₁ d₂, min c₁ c₂, lt_min c₁pos c₂pos, max N₁ N₂, ?_⟩
    intro W B U1 U2 U3 large no5 sub b12 budget u1 u2 u3 dis12 dis13 dis23
      size1 size2 size3 small A2 dense meet degree witness
    obtain ⟨lines,_,rich⟩ := supported_triples witness
    rcases three_or_four no5 dense lines rich with three | four
    · obtain ⟨F,nonzero,deg,captures⟩ := one W B U1 U2 U3
        ((le_max_left _ _).trans large) no5 sub b12 budget u1 u2 u3 dis12 dis13 dis23
        size1 size2 size3 small A2 dense meet degree witness three
      exact ⟨F,nonzero,deg.trans (le_max_left _ _),
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans captures⟩
    · obtain ⟨F,nonzero,deg,captures⟩ := two W B U1 U2 U3
        ((le_max_right _ _).trans large) no5 sub b12 budget u1 u2 u3 dis12 dis13 dis23
        size1 size2 size3 small A2 dense meet degree witness four
      exact ⟨F,nonzero,deg.trans (le_max_right _ _),
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans captures⟩
  · refine ⟨0,1,by norm_num,0,?_⟩
    intro W B U1 U2 U3 large no5 sub b12 budget u1 u2 u3 dis12 dis13 dis23
      size1 size2 size3 small A2 dense meet degree witness
    obtain ⟨lines,rich,_⟩ := supported_triples witness
    have bp : 0 < B.card := by omega
    have wp := bp.trans_le (Finset.card_le_card sub)
    exact False.elim (threshold (strict_density wp bp sub no5 budget dense lines rich))
end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R1
