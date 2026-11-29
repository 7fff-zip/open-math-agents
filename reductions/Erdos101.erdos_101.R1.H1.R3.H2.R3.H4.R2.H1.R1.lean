import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2

/-!
# Star-disjointness density ceiling and uniform capacity-two fourth-pencil pruning

We reduce the light-fiber four-web branch into three steps:
1. `H1`: Any star `A` of four-point lines of `S` through a common point `p ∈ S` satisfies
   the disjointness bound `3 ≤ (S.card - 1) / A.card` in multiplicative form, which
   unconditionally closes the entire range `1 / 3 ≤ η < 1`.
2. `H2`: Whenever a finite set `W` maps under rays from `q` with ray capacity at most 3
   and average fiber size at most 2, filtering to points on rays of fiber size at most 2
   retains at least one quarter of `W` while enforcing uniform ray capacity at most 2.
3. `H3`: The narrowed open core with `0 < η < 1 / 12` and uniform fourth-pencil ray
   capacity at most 2.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Disjointness of four-point lines through a common point `p ∈ S`: at most `(S.card - 1) / 3`
four-point lines of `S` can pass through `p`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    p ∈ S →
    (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    3 * A.card ≤ S.card - 1

/-- Light-fiber pruning: under ray capacity at most 3 and average fiber size at most 2,
retaining only points on rays of size at most 2 preserves at least one quarter of `W`
and enforces uniform ray capacity at most 2. -/
def H2 : Prop :=
  ∀ (W : Finset ℝ²) (q : ℝ²),
    let P := W.image (fun p => line[ℝ, q, p])
    (∀ L ∈ P, (W.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3) →
    W.card ≤ 2 * P.card →
    let W' := W.filter (fun p => (W.filter (fun r => line[ℝ, q, r] = line[ℝ, q, p])).card ≤ 2)
    W.card ≤ 4 * W'.card ∧
    ∀ L ∈ W'.image (fun p => line[ℝ, q, p]),
      (W'.filter (fun p => line[ℝ, q, p] = L)).card ≤ 2

/-- Narrowed open core: `0 < η < 1 / 12` with uniform fourth-pencil ray capacity at most 2. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W4 : Finset ℝ², N ≤ S.card → W4 ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W4.card →
      ∀ q1 q2 q3 q4 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → q4 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        q4 ≠ q1 → q4 ≠ q2 → q4 ≠ q3 → q4 ∉ W4 →
        (∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 2) →
        W4.card ≤ 2 * P4.card → 3 * P4.card ≤ S.card - 1 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2.H1 := by
  intro h1 h2 h3 η hη hη1
  by_cases hη3 : η < 1 / 3
  · obtain ⟨d, c, hc, N, hN⟩ := h3 (η / 4) (by linarith) (by linarith)
    refine ⟨d, c, hc, N, ?_⟩
    intro S W4 hNS hW4S hNC hW4 q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc h41 h42 h43 hq4W4
      hweb hstars P4 hcap _ h3P4 hlight
    let W4' := W4.filter (fun p => (W4.filter (fun r => line[ℝ, q4, r] = line[ℝ, q4, p])).card ≤ 2)
    have hW4'_sub : W4' ⊆ W4 := Finset.filter_subset _ _
    obtain ⟨hretain, hcap'⟩ := h2 W4 q4 hcap hlight
    have hW4'_dense : (η / 4) * (S.card : ℝ) ≤ (W4'.card : ℝ) := by
      have hretR : (W4.card : ℝ) ≤ 4 * (W4'.card : ℝ) := by exact_mod_cast hretain
      linarith
    have hstars' : ∀ p ∈ W4', ∃ A : Finset (AffineSubspace ℝ ℝ²),
        (η / 4) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
      intro p hp
      obtain ⟨A, hAcard, hAprop⟩ := hstars p (hW4'_sub hp)
      have hSnonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hle : (η / 4) * (S.card : ℝ) ≤ η * (S.card : ℝ) := by nlinarith
      exact ⟨A, hle.trans hAcard, hAprop⟩
    let P4' := W4'.image (fun p => line[ℝ, q4, p])
    have hP4'_sub : P4' ⊆ P4 := Finset.image_subset_image hW4'_sub
    have h3P4' : 3 * P4'.card ≤ S.card - 1 :=
      le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card hP4'_sub)) h3P4
    have hW4'_le2P4' : W4'.card ≤ 2 * P4'.card := by
      have hsum : W4'.card = ∑ L ∈ P4', (W4'.filter (fun p => line[ℝ, q4, p] = L)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
      have hle : ∑ L ∈ P4', (W4'.filter (fun p => line[ℝ, q4, p] = L)).card ≤ ∑ _L ∈ P4', 2 :=
        Finset.sum_le_sum (fun L hL => hcap' L hL)
      simp only [Finset.sum_const, smul_eq_mul] at hle
      omega
    obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
      hN S W4' hNS (hW4'_sub.trans hW4S) hNC hW4'_dense q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc
        h41 h42 h43 (fun h => hq4W4 (hW4'_sub h))
        (fun p hp => hweb p (hW4'_sub hp)) hstars' hcap' hW4'_le2P4' h3P4'
    refine ⟨F, hFne, hFdeg, ?_⟩
    have hfilt_sub :
        W4'.filter (fun p => eval (fun i => p i) F = 0) ⊆
          W4.filter (fun p => eval (fun i => p i) F = 0) :=
      Finset.filter_subset_filter _ hW4'_sub
    have hcard_le :
        ((W4'.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
          ((W4.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hfilt_sub
    exact hFcap.trans hcard_le
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro S W4 hNS hW4S _ hW4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstars _ _ _ _ _
    have hη_ge : (1 : ℝ) / 3 ≤ η := not_lt.mp hη3
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hW4posR : (0 : ℝ) < (W4.card : ℝ) := lt_of_lt_of_le (mul_pos hη hSpos) hW4
    have hW4pos : 0 < W4.card := by exact_mod_cast hW4posR
    obtain ⟨p, hpW4⟩ := Finset.card_pos.mp hW4pos
    obtain ⟨A, hAcard, hAprop⟩ := hstars p hpW4
    have hstar_cap : 3 * A.card ≤ S.card - 1 := h1 S p A (hW4S hpW4) hAprop
    have h3Ale : 3 * A.card + 1 ≤ S.card := by omega
    have h3AleR : 3 * (A.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast h3Ale
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1
