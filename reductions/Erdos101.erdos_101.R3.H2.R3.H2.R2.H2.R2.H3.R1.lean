import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Points cut out by pairs of lines through `B` (`R3.H2.R3.H2.R2.H2.R2.H3.R1`)

`H1` is a counting lemma: if every point of `T \ B` lies on two distinct lines `line[ℝ, a, b]`
and `line[ℝ, c, d]` with `a, b, c, d ∈ B`, then `(T \ B).card ≤ B.card ^ 4`, since two distinct
lines meet in at most one point, so each quadruple of `B` accounts for at most one point.

`H2` is the step `R3.H2.R3.H2.R2.H2.R2.H3` with this bound as an additional premise (in the step, every point of `T \ B` is assigned four points of `B` spanning two distinct lines through it).
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical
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
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  ∀ c C : ℕ, 0 < c →
  ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
  NonCollinearFor 5 (T : Set ℝ²) →
  B ⊆ T → B.card ^ 2 ≤ C * T.card →
  K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
  ∀ W : ℝ² → Finset ℝ²,
  (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
  W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
  (T \ B).card ≤ B.card ^ 4 →
  let clash (s : Finset ℝ²) : Prop :=
  ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
  ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
  p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
  ¬ Collinear ℝ (s : Set ℝ²) ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
  line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
  (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
  p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)).card < T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2.H3
  intro hq0 hq1 c C hc
  obtain ⟨K, N, hN⟩ := h2 hq0 hq1 c C hc
  refine ⟨K, N, ?_⟩
  intro T B hm0 hm1 hm2 hm3 hm4 W hW
  exact hN T B hm0 hm1 hm2 hm3 hm4 W hW (h1 T B (fun p hp => by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, -, hab, hcd, hne, h1p, h2p⟩ := hW p hp
    exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1p, h2p⟩))

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R1
