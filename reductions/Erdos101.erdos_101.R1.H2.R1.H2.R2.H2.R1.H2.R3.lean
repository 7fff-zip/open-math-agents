import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Slope-One Diagonal Triple-Line Elimination for Three-Component Configurations (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H2` by removing all lines of slope `1`
(`p 0 - p 1 = q 0 - q 1`) from `B`: distinct parallel slope-`1` triple lines are pairwise
disjoint on `S`, so at most `|S| / 3` lines have slope `1` and at most `1` such line passes
through any point `p ∈ S`, preserving the heavy-core degree condition up to a factor of `1/2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Distinct slope-`1` triple lines of `S` are pairwise disjoint, so at most `|S| / 3` lines
in `B` have slope `1` and at most `1` passes through any given point `p`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ B : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
    let Bd := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
    3 * Bd.card ≤ S.card ∧ ∀ p ∈ S, (Bd.filter (fun L => p ∈ L)).card ≤ 1

/-- Three-component heavy-core triple-line estimate restricted to lines that are neither vertical
nor of slope `1`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      X ⊆ S → Y ⊆ S → Z ⊆ S →
      η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        (∀ p ∈ X, eval (fun i => p i) F = 0) →
        (∀ p ∈ Y, eval (fun i => p i) G = 0) →
        (∀ p ∈ Z, eval (fun i => p i) H = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, (∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
              x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 0 - p 1 ≠ q 0 - q 1) →
          (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 d η hη
  obtain ⟨N₀, hN₀⟩ := h2 d (η / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (2 / η) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S X Y Z hSn hcap hXS hYS hZS hXc hYc hZc F G H hF hG hH hFG hFH hGH
    hF2 hG2 hH2 hFd hGd hHd hXF hYG hZH B hB hXd hYd hZd
  have hB3 : ∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L := by
    intro L hL
    obtain ⟨⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩, _⟩ := hB L hL
    exact ⟨x, hXS hx, y, hYS hy, z, hZS hz, hxy, hzx, hzy, hLxy, hzL⟩
  obtain ⟨hdiag_card, hdiag_deg⟩ := h1 S B hB3
  let Bd := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  let Bnd := B.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 - p 1 ≠ q 0 - q 1)
  have hBsub : B ⊆ Bd ∪ Bnd := by
    intro L hL
    by_cases hd : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hd⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq hdiff
      exact hd ⟨p, hp, q, hq, hpL, hqL, hpq, hdiff⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 2 / η ≤ (n : ℝ) := by
    have hc : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / η) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc.trans (by exact_mod_cast hle)
  have h1_le : (1 : ℝ) ≤ (η / 2) * (n : ℝ) := by
    have := (div_le_iff₀ hη).mp hn_ge
    linarith
  have hdeg_nd : ∀ p ∈ S, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) →
      (η / 2) * (n : ℝ) ≤ ((Bnd.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp hdp
    have hsubp : B.filter (fun L => p ∈ L) ⊆ Bd.filter (fun L => p ∈ L) ∪ Bnd.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      rcases Finset.mem_union.mp (hBsub hLB) with hLd | hLnd
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLd, hpL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLnd, hpL⟩)
    have hcp : (B.filter (fun L => p ∈ L)).card ≤
        (Bd.filter (fun L => p ∈ L)).card + (Bnd.filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hsubp).trans (Finset.card_union_le _ _)
    have hcpR : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
        ((Bd.filter (fun L => p ∈ L)).card : ℝ) + ((Bnd.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hcp
    have hp1 : ((Bd.filter (fun L => p ∈ L)).card : ℝ) ≤ 1 := by exact_mod_cast hdiag_deg p hp
    linarith
  have hBnd_le : (Bnd.card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    refine hN₀ n ((le_max_left N₀ N₁).trans hn) S X Y Z hSn hcap hXS hYS hZS
      (by nlinarith) (by nlinarith) (by nlinarith) F G H hF hG hH hFG hFH hGH
      hF2 hG2 hH2 hFd hGd hHd hXF hYG hZH Bnd ?_
      (fun p hp => hdeg_nd p (hXS hp) (hXd p hp))
      (fun p hp => hdeg_nd p (hYS hp) (hYd p hp))
      (fun p hp => hdeg_nd p (hZS hp) (hZd p hp))
    intro L hL
    obtain ⟨hLB, hnd⟩ := Finset.mem_filter.mp hL
    exact ⟨(hB L hLB).1, fun p hp q hq hpL hqL hpq =>
      ⟨(hB L hLB).2 p hp q hq hpL hqL hpq, hnd p hp q hq hpL hqL hpq⟩⟩
  have hBcard : (B.card : ℝ) ≤ (Bd.card : ℝ) + (Bnd.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hBsub).trans (Finset.card_union_le Bd Bnd)
  have hBdR : 3 * (Bd.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiag_card.trans hSn
  have hlin : (n : ℝ) / 3 ≤ (η / 2) * (n : ℝ) ^ 2 := by nlinarith
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R3
