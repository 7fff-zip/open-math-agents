import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Points cut out by pairs of lines through `B` (`R3.H2.R2.H2.R1.H2.R3.H3.R1`)

`H1` is a counting lemma: if every point of `T \ B` lies on two distinct lines `line[ℝ, a, b]`
and `line[ℝ, c, d]` with `a, b, c, d ∈ B`, then `(T \ B).card ≤ B.card ^ 4`, since two distinct
lines meet in at most one point, so each quadruple of `B` accounts for at most one point.

`H2` is the step `R3.H2.R2.H2.R1.H2.R3.H3` with this bound as an additional premise (in the step, every point of `T` outside `B` lies on two distinct lines spanned by points of `B`).
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R1

open EuclideanGeometry SimpleGraph
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Points on two distinct lines spanned by points of `B` number at most `B.card ^ 4`. -/
def H1 : Prop :=
  ∀ T B : Finset ℝ²,
    (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (T \ B).card ≤ B.card ^ 4

/-- The step with the bound `(T \ B).card ≤ B.card ^ 4` as a premise. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  (
    ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
      (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
          p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
      (T \ B).card ≤ B.card ^ 4 →
      (∀ G ⊆ B,
        let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
          a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
          p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
        (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
        T.card ^ 2 ≤ s * U.card ^ 2) →
      ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
        (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
          A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
        D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
        (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ)^3)
  )

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3.H3
  intro hq0 hq1 s C hs η hη
  obtain ⟨N, hN⟩ := h2 hq0 hq1 s C hs η hη
  refine ⟨N, ?_⟩
  intro T B hm0 hm1 hm2 hm3 hcov
  exact hN T B hm0 hm1 hm2 hm3 hcov (h1 T B (fun p hp =>
    (hcov p (Finset.mem_sdiff.mp hp).1).resolve_left (Finset.mem_sdiff.mp hp).2))

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R1
