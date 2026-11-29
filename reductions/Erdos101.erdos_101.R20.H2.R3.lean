import OMAReductions.R_Erdos101_erdos_101_R20

/-! Reduction via divided-difference minors and real algebraic specialization. -/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Project onto a coordinate separating the points. The third divided differences
of the four ordinates are the constraints defining line-wise quadratic interpolation.
A rank bound on the solution space yields a nonsingular complementary minor. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (D : ℝ), NonCollinearFor 5 (T : Set ℝ²) →
    (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
      (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
      D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0) →
    ∃ (x : ℝ² →ₗ[ℝ] ℝ) (k : ℕ) (v : Fin k → Fin 4 → ℝ²) (c : Fin k → ℝ²),
      Set.InjOn x (T : Set ℝ²) ∧ (T.card : ℝ) ≤ k + D ∧
      Function.Injective c ∧ (∀ s, c s ∈ T) ∧
      (∀ r, Function.Injective (v r) ∧ ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        ∀ i, v r i ∈ T ∧ v r i ∈ L) ∧
      Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
        (∏ j ∈ Finset.univ.erase i, (x (v r i) - x (v r j)))⁻¹ else 0) ≠ 0

/-- Real algebraic specialization for a finite incidence pattern with a marked minor.
Use the separating projection as the first coordinate, then specialize the finite
system of polynomial equations and inequations over the rationals. -/
def H2 : Prop :=
  ∀ (T : Finset ℝ²) (b : ℕ), NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), b ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∀ (x : ℝ² →ₗ[ℝ] ℝ) (k : ℕ) (v : Fin k → Fin 4 → ℝ²) (c : Fin k → ℝ²),
      Set.InjOn x (T : Set ℝ²) →
      Function.Injective c → (∀ s, c s ∈ T) →
      (∀ r, Function.Injective (v r) ∧ ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        ∀ i, v r i ∈ T ∧ v r i ∈ L) →
      Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
        (∏ j ∈ Finset.univ.erase i, (x (v r i) - x (v r j)))⁻¹ else 0) ≠ 0 →
    ∃ U : Finset ℝ², U.card = T.card ∧ (∀ p ∈ U, ∀ i : Fin 2, IsAlgebraic ℚ (p i)) ∧
      NonCollinearFor 5 (U : Set ℝ²) ∧
      (∀ p ∈ U, ∃ A : Finset (AffineSubspace ℝ ℝ²), b ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      ∃ (v : Fin k → Fin 4 → ℝ²) (c : Fin k → ℝ²),
      Set.InjOn (fun p : ℝ² => p 0) (U : Set ℝ²) ∧
      Function.Injective c ∧ (∀ s, c s ∈ U) ∧
      (∀ r, Function.Injective (v r) ∧ ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²),
        ∀ i, v r i ∈ U ∧ v r i ∈ L) ∧
      Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
        (∏ j ∈ Finset.univ.erase i, (v r i 0 - v r j 0))⁻¹ else 0) ≠ 0

/-- In a dense core, every square divided-difference minor omitting at most
a fixed number of columns has zero determinant once the core is large enough.
Only the selected rows enter this geometric cancellation problem. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ D : ℝ, ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    (∀ p ∈ T, ∀ i : Fin 2, IsAlgebraic ℚ (p i)) →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∀ (k : ℕ) (v : Fin k → Fin 4 → ℝ²) (c : Fin k → ℝ²),
      Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) → (T.card : ℝ) ≤ k + D →
      Function.Injective c → (∀ s, c s ∈ T) →
      (∀ r, Function.Injective (v r) ∧ ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        ∀ i, v r i ∈ T ∧ v r i ∈ L) →
      Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
        (∏ j ∈ Finset.univ.erase i, (v r i 0 - v r j 0))⁻¹ else 0) = 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R20.H2 := by
  intro extract specialize cancel η hη D
  obtain ⟨N, hN⟩ := cancel η hη D
  refine ⟨N, ?_⟩
  intro T large cap dense bounded
  obtain ⟨x, k, v, c, hx, hk, hc, hT, hv, hdet⟩ := extract T D cap bounded
  let b := ⌈η * (T.card : ℝ)⌉₊
  have degrees : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), b ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro p hp
    obtain ⟨A, hA, hL⟩ := dense p hp
    exact ⟨A, Nat.ceil_le.mpr hA, hL⟩
  obtain ⟨U, size, alg, capU, degU, w, d, sep, inj, mem, rows, minor⟩ :=
    specialize T b cap degrees x k v c hx hc hT hv hdet
  apply minor
  apply hN U (size ▸ large) alg capU ?_ k w d sep (size ▸ hk) inj mem rows
  intro p hp
  obtain ⟨A, hA, hL⟩ := degU p hp
  exact ⟨A, size ▸ (Nat.ceil_le.mp hA), hL⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R3
