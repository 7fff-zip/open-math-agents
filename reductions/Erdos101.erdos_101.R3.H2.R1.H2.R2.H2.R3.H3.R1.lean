import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Lines spanned by two point classes (`R3.H2.R1.H2.R2.H2.R3.H3.R1`)

`H1` is a counting lemma: if every line of a family `B` is spanned by a point of `X` and a point
of `Y`, then `B` is contained in the image of `X ×ˢ Y` under `(x, y) ↦ line[ℝ, x, y]`, so
`B.card ≤ X.card * Y.card`.

`H2` is the step `R3.H2.R1.H2.R2.H2.R3.H3` with the bound `A.card ≤ S0.card * S1.card` for its line
family `A` as an additional premise (every line of `A` is spanned by a point of `S0` and a point
of `S1`). `main` discharges the premise from `H1`, forgetting the third point of each line.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1 hiding H1 H2 main
open Finset
open scoped BigOperators

/-- Lines spanned by a point of `X` and a point of `Y` number at most `X.card * Y.card`. -/
def H1 : Prop :=
  ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) →
    B.card ≤ X.card * Y.card

/-- The step with the pair-count bound for its line family as a premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
  Irreducible G0 → Irreducible G1 → Irreducible G2 →
  2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
  2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
  2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
  ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
  ∀ S0 S1 S2 : Finset ℝ²,
  S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
  Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
  (∀ p ∈ S0, MvPolynomial.eval (fun i => p i) G0 = 0) →
  (∀ p ∈ S1, MvPolynomial.eval (fun i => p i) G1 = 0) →
  (∀ p ∈ S2, MvPolynomial.eval (fun i => p i) G2 = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, ∃ p ∈ S0, ∃ q ∈ S1, ∃ r ∈ S2, L = line[ℝ, p, q] ∧ r ∈ L) →
  A.card ≤ S0.card * S1.card →
  (A.card : ℝ) < c * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3.H3
  intro hq0 hq1 d c hc
  obtain ⟨N, hN⟩ := h2 hq0 hq1 d c hc
  exact ⟨N, fun n hn G0 G1 G2 i0 i1 i2 a0 b0 a1 b1 a2 b2 hna S0 S1 S2 c0 c1 c2 d01 d02 d12 z0 z1 z2 A hA =>
    hN n hn G0 G1 G2 i0 i1 i2 a0 b0 a1 b1 a2 b2 hna S0 S1 S2 c0 c1 c2 d01 d02 d12 z0 z1 z2 A hA
      (h1 S0 S1 A (fun L hL => by
        obtain ⟨p, hp, q, hq, r, hr, he, -⟩ := hA L hL
        exact ⟨p, hp, q, hq, he⟩))⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1
