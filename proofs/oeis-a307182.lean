import OMAStatements.S_oeis_a307182

-- AI-assisted (Claude). Credit: @timlantin. A307182: closed forms and Zarankiewicz form of the OEIS formula.

namespace OMA.P307182
open OMA.S_oeis_a307182

theorem aEven (k : ℕ) : a (2 * k) = (k : ℤ) * ((k : ℤ) - 1) ^ 2 * ((k : ℤ) - 2) := by
  unfold a
  rw [Even.neg_one_pow (even_two_mul k)]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem aOdd (k : ℕ) : a (2 * k + 1) = (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 := by
  unfold a
  rw [Odd.neg_one_pow (odd_two_mul_add_one k)]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem zEven (K : ℤ) : Z (2 * K) (2 * K - 2) = K * (K - 1) ^ 2 * (K - 2) := by
  unfold Z
  have h1 : (2 * K - 2) / 2 = K - 1 := by omega
  have h2 : (2 * K - 2 - 1) / 2 = K - 2 := by omega
  have h3 : (2 * K) / 2 = K := by omega
  have h4 : (2 * K - 1) / 2 = K - 1 := by omega
  rw [h1, h2, h3, h4]
  ring

theorem zOdd (K : ℤ) : Z (2 * K + 1) (2 * K + 1 - 2) = K ^ 2 * (K - 1) ^ 2 := by
  unfold Z
  have h1 : (2 * K + 1 - 2) / 2 = K - 1 := by omega
  have h2 : (2 * K + 1 - 2 - 1) / 2 = K - 1 := by omega
  have h3 : (2 * K + 1) / 2 = K := by omega
  have h4 : (2 * K + 1 - 1) / 2 = K := by omega
  rw [h1, h2, h3, h4]
  ring

end OMA.P307182

theorem OMA.solution : type_of% @OMA.S_oeis_a307182.main := by
  intro n _
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨fun _ => ?_, fun h => ?_, ?_⟩
    · rw [OMA.P307182.aEven]
      push_cast
      symm
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      ring
    · obtain ⟨j, hj⟩ := h
      omega
    · rw [OMA.P307182.aEven]
      push_cast
      rw [OMA.P307182.zEven]
  · refine ⟨fun h => ?_, fun _ => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := h
      omega
    · rw [OMA.P307182.aOdd]
      push_cast
      symm
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      ring
    · rw [OMA.P307182.aOdd]
      push_cast
      rw [OMA.P307182.zOdd]
