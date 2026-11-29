import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Points cut out by pairs of lines through `B` (`R3.H2.R1.H2.R1.H2.R2.H3.R1`)

`H1` is a counting lemma: if no point of `U` lies in `B` and every point of `U` lies on two distinct
lines `line[ℝ, w 0, w 1]` and `line[ℝ, w 2, w 3]` with all `w j ∈ B`, then `U.card ≤ B.card ^ 4`. Each
quadruple of `B` accounts for at most one point, since two distinct lines meet in at most one point
(and `w 0 ≠ w 1`, `w 2 ≠ w 3`, because a degenerate span is a single point of `B`).

`H2` is the step `R3.H2.R1.H2.R1.H2.R2.H3` with the bound `(U i).card ≤ B.card ^ 4` for each class `U i` as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Points outside `B` on two distinct lines spanned by points of `B` number at most `B.card ^ 4`. -/
def H1 : Prop :=
  ∀ U B : Finset ℝ², (∀ p ∈ U, p ∉ B) →
    (∀ p ∈ U, ∃ w : Fin 4 → ℝ², (∀ j, w j ∈ B) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    U.card ≤ B.card ^ 4

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  (
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
       ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
       NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card^2 ≤ K*V.card →
       ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
       (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
       (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
         (∀ j, w j ∈ B ∧ χ (w j) = (i,j)) ∧
         line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3]) →
         (∀ i, (U i).card ≤ B.card ^ 4) →
       ∀ G : Finset (AffineSubspace ℝ ℝ²),
       (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
       (G.card : ℝ) < ε * (V.card : ℝ)^2
  )

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H3
  intro hq0 hq1 K ε hε
  obtain ⟨N, hN⟩ := h2 hq0 hq1 K ε hε
  exact ⟨N, fun V B hNV hVB h5 hBK χ U hU hUd hw =>
    hN V B hNV hVB h5 hBK χ U hU hUd hw (fun i => h1 (U i) B
      (fun p hp => Finset.disjoint_left.mp hVB (hU i hp))
      (fun p hp => by
        obtain ⟨w, hwB, hne, h1p, h2p⟩ := hw i p hp
        exact ⟨w, fun j => (hwB j).1, hne, h1p, h2p⟩))⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1
