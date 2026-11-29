import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    F ≠ 0 ∧ 1 ≤ F.totalDegree ∧ 4 ≤ d

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ M N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  F ≠ 0 → 4 ≤ d → (pderiv 0 F).totalDegree ≤ F.totalDegree → (pderiv 1 F).totalDegree ≤ F.totalDegree →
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
  obtain ⟨hF0, _, hd4⟩ := h1 d F hFi hF4 hFd
  exact hMN n hn S hSn h5 F hFi hF4 hFd hF0 hd4 (h3 F) (h2 F) hFS

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2
