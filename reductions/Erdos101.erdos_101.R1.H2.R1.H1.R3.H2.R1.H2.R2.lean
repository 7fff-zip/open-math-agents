import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1
import Mathlib

/-!
# Horizontal Four-Point Line Elimination for Elekes-Szabó Rigidity (`R2`)

Distinct horizontal four-point lines in `S` are pairwise disjoint on `S`, so at most
`|S| / 4 ≤ n / 4` of the `> ε n^2` non-vertical four-point lines are horizontal. Removing them
leaves `> (ε / 2) n^2` strictly oblique (neither vertical nor horizontal) four-point lines for
all sufficiently large `n`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Any finite planar set `S` determines at most `|S| / 4` horizontal four-point lines. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card

/-- Elekes-Szabó rigidity restricted to a dense family `A` of strictly oblique (neither vertical
nor horizontal) four-point lines on an irreducible plane curve of degree `4 ≤ deg F ≤ d`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          ε * (n : ℝ) ^ 2 < (A.card : ℝ) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro hhoriz hcore d ε hε
  obtain ⟨N₀, hN₀⟩ := hcore d (ε / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / (2 * ε)) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S hSn hcap F hF hF4 hFd hvan A hA hdense
  let Ah := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let Ao := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 1 ≠ q 1)
  have hsub : A ⊆ Ah ∪ Ao := by
    intro L hL
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hh⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h1
      exact hh ⟨p, hp, q, hq, hpL, hqL, hpq, h1⟩
  have hcard_le : A.card ≤ Ah.card + Ao.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Ah Ao)
  have hcard_R : (A.card : ℝ) ≤ (Ah.card : ℝ) + (Ao.card : ℝ) := by exact_mod_cast hcard_le
  have hhor_nat : 4 * Ah.card ≤ n := (hhoriz S A (fun L hL => (hA L hL).1)).trans hSn
  have hhor_R : 4 * (Ah.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhor_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 1 / (2 * ε) ≤ (n : ℝ) := by
    have hc : 1 / (2 * ε) ≤ (Nat.ceil (1 / (2 * ε)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / (2 * ε)) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (n : ℝ) / 4 ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have h1' : 1 ≤ 2 * ε * (n : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hn_ge
      linarith
    nlinarith
  refine hN₀ n ((le_max_left N₀ N₁).trans hn) S hSn hcap F hF hF4 hFd hvan Ao ?_ (by linarith)
  intro L hL
  obtain ⟨hLA, hnh⟩ := Finset.mem_filter.mp hL
  exact ⟨(hA L hLA).1, fun p hp q hq hpL hqL hpq =>
    ⟨(hA L hLA).2 p hp q hq hpL hqL hpq, hnh p hp q hq hpL hqL hpq⟩⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R2
