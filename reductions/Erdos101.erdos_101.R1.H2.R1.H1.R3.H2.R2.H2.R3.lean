import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2
import Mathlib

/-!
# Non-Vertical Four-Point Line Extraction under Melchior's Inequality (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2.H2` by stripping vertical four-point
lines: distinct vertical four-point lines are pairwise disjoint on `S`, so at most
`|S| / 4 ≤ n / 4` of the `> ε n^2` four-point lines are vertical, leaving `> (ε / 2) n^2`
non-vertical four-point lines while preserving Melchior's ordinary-line premise.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Any finite planar set `S` determines at most `|S| / 4` vertical four-point lines. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card

/-- Elekes-Szabó rigidity under Melchior's inequality restricted to a dense family `A` of
non-vertical four-point lines on an irreducible curve of degree `4 ≤ deg F ≤ d`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
          ε * (n : ℝ) ^ 2 < (A.card : ℝ) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N₀, hN₀⟩ := h2 d (ε / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / (2 * ε)) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S hSn hcap hmel F hF hF4 hFd hvan hdense
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let A := hfin.toFinset
  have hAcard_eq : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  let Av := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Anv := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)
  have hAsub : A ⊆ Av ∪ Anv := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h0
      exact hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  have hcard_le : A.card ≤ Av.card + Anv.card :=
    (Finset.card_le_card hAsub).trans (Finset.card_union_le Av Anv)
  have hcard_R : (A.card : ℝ) ≤ (Av.card : ℝ) + (Anv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_nat : 4 * Av.card ≤ n := (h1 S A hA).trans hSn
  have hvert_R : 4 * (Av.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvert_nat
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
  rw [hAcard_eq] at hdense
  refine hN₀ n ((le_max_left N₀ N₁).trans hn) S hSn hcap hmel F hF hF4 hFd hvan Anv ?_ (by linarith)
  intro L hL
  obtain ⟨hLA, hnv⟩ := Finset.mem_filter.mp hL
  exact ⟨hA L hLA, hnv⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R3
