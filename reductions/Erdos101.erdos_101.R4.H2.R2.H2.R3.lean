import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2

/-! Reduce four-point lines to concentration of triples on one cubic and a bound
on secants of that cubic passing through a point of the curve outside it. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4 (four_lines_finite four_points line_mem_four_of_subset)
open OMA.R_Erdos101_erdos_101_R4_H2_R2 (four_lines_le_three_of_deg_le_three)

/-- Inverse triple-line estimate. A dense family of triple lines on a
bounded-degree curve has a positive-density subfamily whose triples all
lie on one irreducible cubic. In the component pigeonhole argument of
Elekes and Szabó, Theorem 4.1, a linear component contributes only four
possible marked points under the no-five assumption. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), c * (S.card : ℝ)^2 ≤ A.card →
    (∀ L ∈ A, (∃ a b : ℝ², a ≠ b ∧ line[ℝ,a,b] = L) ∧
      3 ≤ (S.filter (fun p => p ∈ L)).card) →
    ∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree = 3 ∧
      δ * (S.card : ℝ)^2 ≤ (A.filter (fun L =>
        3 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card)).card

/-- Mixed secant estimate. Two marked points are on an irreducible cubic
and the third is off it on a bounded-degree curve. After factoring the
latter curve, the off-cubic mark belongs to a different component, so
the union of the marked components cannot itself be a cubic. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F G : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    Irreducible G → G.totalDegree = 3 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, (∃ a b : ℝ², a ≠ b ∧ line[ℝ,a,b] = L) ∧
      2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card ∧
      ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G ≠ 0 ∧ eval (fun i => p i) F = 0) →
    (A.card : ℝ) ≤ ε * (S.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2.H2 := by
  classical
  intro inverse mixed d c hc
  obtain ⟨δ, hδ, N, hN⟩ := inverse d c hc
  obtain ⟨M, hM⟩ := mixed d (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / δ)
  refine ⟨max K (max N M), ?_⟩
  intro S hsize hnc F hF _ hd hvan
  have hK' : K ≤ S.card := (le_max_left ..).trans hsize
  have hNM : max N M ≤ S.card := (le_max_right ..).trans hsize
  let A := (four_lines_finite S).toFinset
  have hA (L) (h : L ∈ A) := (four_lines_finite S).mem_toFinset.mp h
  have hline {L} (h : L ∈ A) : ∃ a b : ℝ², a ≠ b ∧ line[ℝ,a,b] = L := by
    obtain ⟨a, _, b, _, hab, he⟩ := (hA L h).1
    exact ⟨a,b,hab,he⟩
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
  by_contra! hdense
  obtain ⟨G, hG, hdeg, hmany⟩ :=
    hN S ((le_max_left ..).trans hNM) hnc F hF hd hvan A hdense
      (fun L h => ⟨hline h, by rw [four_points (hA L h)]; decide⟩)
  let B := A.filter (fun L => 3 ≤
    (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card)
  change δ * (S.card : ℝ)^2 ≤ B.card at hmany
  let T := S.filter (fun p => eval (fun i => p i) G = 0)
  let E := (four_lines_finite T).toFinset
  have hE : E.card ≤ 3 := by
    rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
    exact four_lines_le_three_of_deg_le_three hG.ne_zero hdeg.le
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hmix := hM S ((le_max_right ..).trans hNM) hnc F G hF hd hG hdeg (B \ E) (by
    intro L hL
    obtain ⟨hb, he⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨ha, hthree⟩ := Finset.mem_filter.mp hb
    refine ⟨hline ha, le_trans (by decide : 2 ≤ 3) hthree, ?_⟩
    by_contra! hnone
    apply he
    apply (four_lines_finite T).mem_toFinset.mpr
    apply line_mem_four_of_subset (Finset.filter_subset ..) (hA L ha)
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hs, by
      by_contra hn
      exact hnone p hs hl hn (hvan p hs)⟩)
  have hb : B.card ≤ (B \ E).card + E.card := by
    have h := Finset.card_le_card (show B ⊆ (B \ E) ∪ E by
      intro L hL
      by_cases he : L ∈ E <;> simp [he, hL])
    exact h.trans (Finset.card_union_le ..)
  have hb' : (B.card : ℝ) ≤ ((B \ E).card : ℝ) + 3 := by
    exact_mod_cast hb.trans (Nat.add_le_add_left hE _)
  have hn : 6 / δ < (S.card : ℝ) := hK.trans_le (by exact_mod_cast hK')
  have hlarge := (div_lt_iff₀ hδ).mp hn
  have hone : 1 ≤ S.card := by
    by_contra! hz
    have : S.card = 0 := by omega
    norm_num [this] at hlarge
  have hsq : (S.card : ℝ) ≤ (S.card : ℝ)^2 := by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast hone
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3
