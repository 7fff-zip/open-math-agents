import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², (linesWithPointsFor 4 (S : Set ℝ²)).Finite

def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * (S.card - 1)

def H4 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  (linesWithPointsFor 4 (S : Set ℝ²)).Finite →
  (∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4) ∧ 12 * A.card ≤ S.card * (S.card - 1)) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  let Off := (S ×ˢ S).filter (fun v => v.1 ≠ v.2)
  ∃ Bad : Finset (ℝ² × ℝ²), Bad ⊆ Off ∧ (Bad.card : ℝ) ≤ η * (n : ℝ) ^ 2 ∧
    ∀ v ∈ Off \ Bad,
      ((Off \ Bad).filter (fun v' =>
        M < ((S ×ˢ S).filter (fun u =>
          (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
            line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧ z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
          (∃ z ∈ S, u.1 ≠ v'.1 ∧ u.2 ≠ v'.2 ∧ z ≠ u.1 ∧ z ≠ v'.1 ∧ z ≠ u.2 ∧ z ≠ v'.2 ∧
            line[ℝ, u.1, v'.1] ≠ line[ℝ, u.2, v'.2] ∧ z ∈ line[ℝ, u.1, v'.1] ∧ z ∈ line[ℝ, u.2, v'.2]))).card)).card ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 d η hη
  obtain ⟨M, N, hMN⟩ := h4 d η hη
  refine ⟨M, N, fun n hn S hSn h5 F hFi hF4 hFd hFS => ?_⟩
  exact hMN n hn S hSn h5 (h1 S) (fun A hA => ⟨h2 S h5 A hA, h3 S h5 A hA⟩) F hFi hF4 hFd hFS

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3
