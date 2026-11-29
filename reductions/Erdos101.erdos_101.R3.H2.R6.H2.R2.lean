import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6

/-!
# Opposite sides of rich quadrangles

Choose a four-point line missing the anchors as the line at infinity.
Two of its points specify coordinate directions. The residual estimate
counts four-point lines through two cells whose rows and columns all
contain three points.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Apply graph removal for the four-clique to the graph joining pairs on
four-point lines. Its original collinear four-cliques are edge-disjoint.
Among the resulting positive density of four-cliques, those with three
collinear vertices cost only O(n³). Choose opposite sides of each remaining
quadrangle. A baseline has twelve ordered choices for its two vertices,
and an opposite side has twelve choices for its own pair. Averaging gives
quadratically many baselines, each with a pair seeing quadratically many
opposite sides through four-point lines. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ k N : ℕ, 0 < k ∧ ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    let R := linesWithPointsFor 4 (T : Set ℝ²)
    T.card ^ 2 ≤ s * R.ncard →
    ∃ F : Finset (AffineSubspace ℝ ℝ²), (↑F : Set _) ⊆ R ∧
      T.card ^ 2 ≤ k * F.card ∧ ∀ L ∈ F,
      ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      ∃ G : Finset (AffineSubspace ℝ ℝ²), (↑G : Set _) ⊆ R ∧
        T.card ^ 2 ≤ k * G.card ∧ ∀ M ∈ G,
          2 ≤ (T.filter (fun x => x ∈ M ∧ x ∉ L ∧
            line[ℝ,p,x] ∈ R ∧ line[ℝ,q,x] ∈ R)).card

/-- Projective change of chart at an anchor-free baseline. In affine
coordinates taking p,q to (0,0),(1,0), use the two coordinates x/y and
(x-1)/y. Each pencil through a pole becomes a parallel family. A rich
pencil line loses exactly its pole, hence gives a three-point fiber.
Every opposite side avoiding the four deleted points keeps all four
points. Its distinct images can therefore be counted in the new chart. -/
def H2 : Prop :=
  ∀ (T B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (p q : ℝ²),
    let R := linesWithPointsFor 4 (T : Set ℝ²)
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → L ∈ R →
    (∀ b ∈ B, b ∉ L) → p ∈ T → q ∈ T → p ∈ L → q ∈ L → p ≠ q →
    (∀ z ∈ T, z ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²), (↑G : Set _) ⊆ R →
    (∀ M ∈ G, ∀ z ∈ T, z ∈ L → z ∉ M) →
    (∀ M ∈ G, 2 ≤ (T.filter (fun x => x ∈ M ∧ x ∉ L ∧
      line[ℝ,p,x] ∈ R ∧ line[ℝ,q,x] ∈ R)).card) →
    ∃ S A : Finset ℝ², S.card + 4 = T.card ∧ A.card = B.card ∧ A ⊆ S ∧
      NonCollinearFor 5 (S : Set ℝ²) ∧
      (∀ z ∈ S, z ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) ∧
      (∀ (i : Fin 2) (t : ℝ), (S.filter (fun x => x.ofLp i = t)).card ≤ 3) ∧
      ∃ J : Finset (AffineSubspace ℝ ℝ²), J.card = G.card ∧
        (↑J : Set _) ⊆ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ M ∈ J, 2 ≤ (S.filter (fun x => x ∈ M ∧ ∀ i : Fin 2,
          (S.filter (fun y => y.ofLp i = x.ofLp i)).card = 3)).card

/-- Regard S as the edges of the bipartite graph of occupied rows and
columns. Both degrees are at most three. Count only rich lines that
join two cells having degree three at both endpoints. -/
def H3 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ S A : Finset ℝ², N ≤ S.card →
    A ⊆ S → A.card ^ 2 ≤ C * S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ z ∈ S, z ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) →
    (∀ (i : Fin 2) (t : ℝ), (S.filter (fun x => x.ofLp i = t)).card ≤ 3) →
    ∀ J : Finset (AffineSubspace ℝ ℝ²),
      (↑J : Set _) ⊆ linesWithPointsFor 4 (S : Set ℝ²) →
      (∀ M ∈ J, 2 ≤ (S.filter (fun x => x ∈ M ∧ ∀ i : Fin 2,
        (S.filter (fun y => y.ofLp i = x.ofLp i)).card = 3)).card) →
      k * J.card < S.card ^ 2

private lemma meeting_bound {T D : Finset ℝ²} {F : Finset (AffineSubspace ℝ ℝ²)}
    (rich : (↑F : Set _) ⊆ linesWithPointsFor 4 (T : Set ℝ²))
    (meet : ∀ L ∈ F, ∃ x ∈ D, x ∈ L) : F.card ≤ D.card * T.card := by
  let joins := (D ×ˢ T).image (fun xy => line[ℝ, xy.1, xy.2])
  have cover : F ⊆ joins := by
    intro L hL
    obtain ⟨x, hx, hxL⟩ := meet L hL
    obtain ⟨a, ha, b, hb, hab, eq⟩ := (rich hL).1
    subst L
    have usePoint (y : ℝ²) (hy : y ∈ T) (hyL : y ∈ line[ℝ,a,b]) (hne : x ≠ y) :
        line[ℝ,a,b] ∈ joins :=
      Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hne⟩
    by_cases hxa : x = a
    · exact usePoint b hb (right_mem_affineSpan_pair ..) (hxa ▸ hab)
    · exact usePoint a ha (left_mem_affineSpan_pair ..) hxa
  exact (Finset.card_le_card cover).trans
    (Finset.card_image_le.trans_eq (Finset.card_product D T))

private lemma four_on_baseline {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (rich : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun x => x ∈ L)).card = 4 := by
  have eq : (↑(T.filter (fun x => x ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext x
    simp [and_comm]
  rw [← Set.ncard_coe_finset, eq]
  exact rich.2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R6.H2 := by
  intro extract chart sparse s C hs
  obtain ⟨k, N, hk, large⟩ := extract s hs
  obtain ⟨P, bound⟩ := sparse (2*k) (2*C) (by omega)
  refine ⟨max N (P + 8*k + k^2*C + 8), ?_⟩
  intro T B hT cap sub budget _dep generated
  have hn := (le_max_right _ _).trans hT
  by_contra! dense
  obtain ⟨F, richF, sizeF, baselines⟩ :=
    large T ((le_max_left _ _).trans hT) cap dense
  have cheap : k * B.card < T.card := by
    by_contra! h
    have sqbound := Nat.mul_le_mul_left (k^2) budget
    have sqle := Nat.pow_le_pow_left h 2
    rw [mul_pow] at sqle
    have hlt : k^2*C*T.card < T.card*T.card :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    nlinarith only [sqbound, sqle, hlt]
  obtain ⟨L, hLF, clean⟩ : ∃ L ∈ F, ∀ b ∈ B, b ∉ L := by
    by_contra! every
    have hle := Nat.mul_le_mul_left k (meeting_bound richF every)
    have hlt := Nat.mul_lt_mul_of_pos_right cheap (show 0 < T.card by omega)
    nlinarith only [hle, sizeF, hlt]
  obtain ⟨p, hp, q, hq, hpL, hqL, hpq, G, richG, sizeG, sides⟩ := baselines L hLF
  let D := T.filter (fun x => x ∈ L)
  let bad := G.filter (fun M => ∃ x ∈ D, x ∈ M)
  let good := G \ bad
  have badSub : bad ⊆ G := Finset.filter_subset _ _
  have goodSub : good ⊆ G := Finset.sdiff_subset
  have hbad : bad.card ≤ 4 * T.card := by
    rw [← four_on_baseline (richF hLF)]
    exact meeting_bound (fun _ h => richG (badSub h)) (fun M h => (Finset.mem_filter.mp h).2)
  have split : good.card + bad.card = G.card := Finset.card_sdiff_add_card_eq_card badSub
  have retained : T.card ^ 2 ≤ (2*k)*good.card := by
    have cost := Nat.mul_le_mul_left (2*k) hbad
    have absorb := Nat.mul_le_mul_right T.card (show 8*k ≤ T.card by omega)
    have sum := congrArg (fun t => k*t) split
    nlinarith only [cost, absorb, sizeG, sum]
  have avoids : ∀ M ∈ good, ∀ z ∈ T, z ∈ L → z ∉ M := by
    intro M hM z hz hzL hzM
    exact (Finset.mem_sdiff.mp hM).2 (Finset.mem_filter.mpr
      ⟨goodSub hM, z, Finset.mem_filter.mpr ⟨hz, hzL⟩, hzM⟩)
  obtain ⟨S, A, hS, hA, hAS, capS, genS, fibers, J, hJ, richJ, cells⟩ :=
    chart T B L p q cap sub (richF hLF) clean hp hq hpL hqL hpq generated
      good (fun _ h => richG (goodSub h)) avoids (fun M h => sides M (goodSub h))
  have budgetS : A.card^2 ≤ (2*C)*S.card := by
    rw [hA]
    have scale := Nat.mul_le_mul_left C (show T.card ≤ 2*S.card by omega)
    nlinarith only [budget, scale]
  have few := bound S A (by omega) hAS budgetS capS genS fibers J richJ cells
  rw [hJ] at few
  exact (not_lt_of_ge (retained.trans' (Nat.pow_le_pow_left (by omega : S.card ≤ T.card) 2))) few

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2
