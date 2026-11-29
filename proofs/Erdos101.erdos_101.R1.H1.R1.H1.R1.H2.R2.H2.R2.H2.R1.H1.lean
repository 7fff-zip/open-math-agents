import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1
import Mathlib
namespace OMAProof71115H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro η hη
  refine ⟨η ^ 3 / 16, div_pos (pow_pos hη 3) (by norm_num), ⌈4 / η⌉₊ + 1, ?_⟩
  intro X Y _ P W n hN hY hP hW
  have hnN : (⌈4 / η⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hN
  have hceil := Nat.le_ceil (4 / η)
  have hn4 : 4 ≤ η * n := by
    have h1 : 4 / η ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hη] at h1
    linarith
  by_contra hcon
  push Not at hcon
  set Q := (Finset.univ : Finset Y).offDiag with hQ
  have hswap : ∑ a ∈ P, (((W a).offDiag.card : ℕ) : ℝ) =
      ∑ q ∈ Q, ((P.filter (fun a => q.1 ∈ W a ∧ q.2 ∈ W a)).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    have e : ∀ a, (W a).offDiag = Q.filter (fun q => q.1 ∈ W a ∧ q.2 ∈ W a) := by
      intro a
      ext q
      simp only [hQ, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    simp only [e, Finset.card_filter]
    exact Finset.sum_comm
  have hup : ∑ q ∈ Q, ((P.filter (fun a => q.1 ∈ W a ∧ q.2 ∈ W a)).card : ℝ) ≤
      Q.card * (η ^ 3 / 16 * (n : ℝ) ^ 2) := by
    calc _ ≤ ∑ _q ∈ Q, η ^ 3 / 16 * (n : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun q hq => (hcon q.1 q.2 (Finset.mem_offDiag.mp hq).2.2).le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQc : (Q.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : Q.card ≤ n * n := by
      rw [hQ, Finset.offDiag_card, Finset.card_univ]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hY hY)
    calc (Q.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
      _ = (n : ℝ) ^ 2 := by push_cast; ring
  have hηn2 : 0 ≤ η * n / 2 := by linarith
  have hηn4 : 0 ≤ η * n / 4 := by linarith
  have hlow : ∀ a ∈ P, (η * n / 2) * (η * n / 4) ≤ (((W a).offDiag.card : ℕ) : ℝ) := by
    intro a ha
    have hw : η * n / 2 ≤ ((W a).card : ℝ) := by have := hW a ha; linarith
    rw [Finset.offDiag_card]
    have hle : (W a).card ≤ (W a).card * (W a).card := Nat.le_mul_self _
    rw [Nat.cast_sub hle, Nat.cast_mul]
    have h1 : η * n / 4 ≤ ((W a).card : ℝ) - 1 := by linarith
    calc (η * n / 2) * (η * n / 4) ≤ ((W a).card : ℝ) * (((W a).card : ℝ) - 1) :=
          mul_le_mul hw h1 hηn4 (by linarith)
      _ = _ := by ring
  have hsumlow : (P.card : ℝ) * ((η * n / 2) * (η * n / 4)) ≤
      ∑ a ∈ P, (((W a).offDiag.card : ℕ) : ℝ) := by
    calc _ = ∑ _a ∈ P, (η * n / 2) * (η * n / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have k1 : η * (n : ℝ) ^ 2 * ((η * n / 2) * (η * n / 4)) ≤ P.card * ((η * n / 2) * (η * n / 4)) :=
    mul_le_mul_of_nonneg_right hP (mul_nonneg hηn2 hηn4)
  have k2 : (Q.card : ℝ) * (η ^ 3 / 16 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (η ^ 3 / 16 * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hQc
      (mul_nonneg (div_nonneg (pow_pos hη 3).le (by norm_num)) (sq_nonneg _))
  have e1 : η * (n : ℝ) ^ 2 * ((η * n / 2) * (η * n / 4)) = η ^ 3 * (n : ℝ) ^ 4 / 8 := by ring
  have e2 : (n : ℝ) ^ 2 * (η ^ 3 / 16 * (n : ℝ) ^ 2) = η ^ 3 * (n : ℝ) ^ 4 / 16 := by ring
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ 4 / η := by positivity
    linarith
  have k3 : 0 < η ^ 3 * (n : ℝ) ^ 4 := mul_pos (pow_pos hη 3) (pow_pos hnpos 4)
  linarith

end OMAProof71115H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1.H1 := OMAProof71115H1.main
