import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3
import Mathlib

/-!
# Lines spanned by two point classes (`R1.H2.R3.H2.R2.H4.R3.H1.R1`)

`H1` is a counting lemma: if every line of a family `B` is spanned by a point of `X` and a point
of `Y`, then `B` lies in the image of `X ×ˢ Y` under `(x, y) ↦ line[ℝ, x, y]`, so
`B.card ≤ X.card * Y.card`.

`H2` is the step `R1.H2.R3.H2.R2.H4.R3.H1` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Lines spanned by a point of `X` and a point of `Y` number at most `X.card * Y.card`. -/
def H1 : Prop :=
  ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) →
    B.card ≤ X.card * Y.card

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) →
      B.card ≤ X.card * Y.card) →
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d →
        ¬ Associated G0 G1 →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G0 = 0) →
        (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G1 = 0) →
        (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G2 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3.H1 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3.H1
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R3_H1_R1
