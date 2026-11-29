import OMAStatements.S_oeis_a098301
import Mathlib

open OMA.S_oeis_a098301

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a098301.main) := by
  classical
  intro h
  have h1 := h 1 le_rfl
  have ns (n : ℕ) (hn : 1 < n ∧ n < 4) : ¬ IsSquare n := by
    rintro ⟨s, rfl⟩
    have : 1 < s := Nat.mul_self_lt_mul_self_iff.mp hn.1
    have : s < 2 := Nat.mul_self_lt_mul_self_iff.mp hn.2
    omega
  have v1 : A007654 2 = 3 := by
    rw [A007654, show 2 - 1 = Nat.count IsA007654 3 by
      simp [Nat.count_succ, IsA007654, show IsSquare 0 from ⟨0, rfl⟩]]
    exact Nat.nth_count ⟨by norm_num, 1, rfl⟩
  have v2 : A046184 1 = 1 := by
    rw [A046184, show 1 - 1 = Nat.count IsA046184 1 by simp [Nat.count_succ, IsA046184]]
    exact Nat.nth_count ⟨le_rfl, 1, rfl⟩
  have v3 : A055793 3 = 4 := by
    rw [A055793, show 3 - 1 = Nat.count IsA055793 4 by
      simp [Nat.count_succ, IsA055793, show IsSquare 0 from ⟨0, rfl⟩,
        show IsSquare 1 from ⟨1, rfl⟩, ns 2 ⟨by omega, by omega⟩, ns 3 ⟨by omega, by omega⟩]]
    exact Nat.nth_count ⟨⟨2, rfl⟩, 1, rfl⟩
  simp [A007655, v1, v2, v3, a, Polynomial.Chebyshev.T_two] at h1
