import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree →
    F ≠ 0 ∧ 1 ≤ F.totalDegree

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ,
  Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  F ≠ 0 → G ≠ 0 → H ≠ 0 → (pderiv 0 F).totalDegree ≤ F.totalDegree → (pderiv 1 F).totalDegree ≤ F.totalDegree →
  ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
  Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
  (∀ x ∈ U, eval (fun i => x i) F = 0) → (∀ y ∈ V, eval (fun i => y i) G = 0) →
  (∀ z ∈ W, eval (fun i => z i) H = 0) →
  ((((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 0 ≠ q.2.1 0 ∧ q.1.2 0 ≠ q.2.2 0 ∧ q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 d η hη
  obtain ⟨N, hN⟩ := h4 d η hη
  refine ⟨N, fun n hn F G H hFi hGi hHi hFG hF2 hG2 hH2 hFd hGd hHd U V W hUn hVn hWn hUV h5 hFU hGV hHW => ?_⟩
  exact hN n hn F G H hFi hGi hHi hFG hF2 hG2 hH2 hFd hGd hHd
    (h1 F hFi hF2).1 (h1 G hGi hG2).1 (h1 H hHi hH2).1 (h3 F) (h2 F) U V W hUn hVn hWn hUV h5 hFU hGV hHW

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3
