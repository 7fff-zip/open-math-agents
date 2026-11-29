import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2
import Mathlib

/-!
# Dense six-center configurations for the three-color incidence step

H1 counts ordered choices of two points in each color. All twelve cross-color
pairs span distinct lines. Each line carries an additional point of the missing
color outside the six centers. The proof uses the Ruzsa–Szemerédi triangle
removal argument followed by three finite Cauchy–Schwarz inequalities.

H2 asks whether a positive density of these configurations forces a common
bounded-degree curve through a positive proportion of the points. This
geometric extraction is open here. Its hypothesis refers only to the three
colored sets and their lines.

The complete Lean proof of H1 is available at
https://github.com/rodolfoquint/open-math-agents/blob/d13a2519d2d5f272fa23e0f2333c1d6890d0047f/research/erdos101/DenseShadowBoxes.lean

Credit: @weed1231 for the parent Melchior reduction (#60367).
See J. Solymosi, arXiv:2206.00889, §2.1 for the six-point triangle argument.
-/

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R2.H2.R1 of step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R2.H2
-- Credit: @rodolfoquint

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Positive density of completed six-center configurations. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  let n := (W1 ∪ W2 ∪ W3).card
  N ≤ n → ∀ T : Finset (ℝ² × ℝ² × ℝ²), η * (n : ℝ)^2 ≤ T.card →
  (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  κ * (n : ℝ)^6 ≤ (univ.filter (fun q : (W1 × W1) × (W2 × W2) × (W3 × W3) =>
      let A : Finset ℝ² := {q.1.1.val, q.1.2.val}
      let B : Finset ℝ² := {q.2.1.1.val, q.2.1.2.val}
      let C : Finset ℝ² := {q.2.2.1.val, q.2.2.2.val}
      A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
  (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
  (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
  (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
  (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z]))).card

/-- Curve extraction from the configurations alone. -/
def H2 : Prop :=
  (∀ (S D : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
    (∀ l ∈ L, l ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (L.filter (fun l => ∃ b ∈ D, b ∈ l)).card ≤ D.card * S.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p v : ℝ²) (s : ℝ), eval (fun i => p i + s * v i) F ≠ 0 →
    ∀ R : Finset ℝ, (R.filter (fun t => eval (fun i => p i + t * v i) F = 0)).card ≤ d) →
  ∀ κ : ℝ, 0 < κ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  let U := W1 ∪ W2 ∪ W3
  N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
  (5 ≤ U.card → (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
    (linesWithPointsFor 2 (U : Set ℝ²)).ncard) →
  κ * (U.card : ℝ)^6 ≤ (univ.filter (fun q : (W1 × W1) × (W2 × W2) × (W3 × W3) =>
      let A : Finset ℝ² := {q.1.1.val, q.1.2.val}
      let B : Finset ℝ² := {q.2.1.1.val, q.2.1.2.val}
      let C : Finset ℝ² := {q.2.2.1.val, q.2.2.2.val}
      A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
  (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
  (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
  (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
  (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z]))).card →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (U.card : ℝ) ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2.H2 := by
  intro count extract hcap hroot η hη
  obtain ⟨κ,hκ,N₁,hcount⟩ := count η hη
  obtain ⟨d,c,hc,N₂,hextract⟩ := extract hcap hroot κ hκ
  refine ⟨d,c,hc,max N₁ N₂,?_⟩
  intro W1 W2 W3 h12 h13 h23 hsize h5 hm T hd hT hi
  exact hextract W1 W2 W3 h12 h13 h23 ((Nat.le_max_right _ _).trans hsize) h5 hm
    (hcount W1 W2 W3 h12 h13 h23 ((Nat.le_max_left _ _).trans hsize) T hd hT hi)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2_H2_R1
