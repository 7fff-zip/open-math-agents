import OMAReductions.R_mo_37529_R1
import Mathlib

namespace OMAmo37529H2

/-- Triangle-wave fold of `ℤ` onto `[0, N]` with period `2N`. -/
def fold (N : ℕ) (x : ℤ) : ℤ :=
  if x % (2 * (N : ℤ)) ≤ N then x % (2 * (N : ℤ)) else 2 * (N : ℤ) - x % (2 * (N : ℤ))

lemma emod_bounds (N : ℕ) (hN : 0 < N) (x : ℤ) :
    0 ≤ x % (2 * (N : ℤ)) ∧ x % (2 * (N : ℤ)) < 2 * (N : ℤ) := by
  have hM : (0 : ℤ) < 2 * (N : ℤ) := by omega
  exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩

lemma fold_bounds (N : ℕ) (hN : 0 < N) (x : ℤ) : 0 ≤ fold N x ∧ fold N x ≤ N := by
  have := emod_bounds N hN x
  unfold fold
  split_ifs <;> omega

/-- Two integers in the same residue window `[lam, M - lam]` at distance `< lam` lie in the
same block of length `M`. -/
lemma same_block (M : ℤ) (hM : 0 < M) (lam : ℕ) (x y : ℤ) (hxy : (x - y).natAbs < lam)
    (hx1 : (lam : ℤ) ≤ x % M) (hx2 : x % M ≤ M - lam)
    (hy1 : (lam : ℤ) ≤ y % M) (hy2 : y % M ≤ M - lam) : x / M = y / M := by
  have ex := Int.mul_ediv_add_emod x M
  have ey := Int.mul_ediv_add_emod y M
  rcases lt_trichotomy (x / M) (y / M) with h | h | h
  · exfalso
    have : M * (x / M) + M ≤ M * (y / M) := by
      have := mul_le_mul_of_nonneg_left (show x / M + 1 ≤ y / M by omega) hM.le
      linarith
    generalize M * (x / M) = A at *
    generalize M * (y / M) = B at *
    omega
  · exact h
  · exfalso
    have : M * (y / M) + M ≤ M * (x / M) := by
      have := mul_le_mul_of_nonneg_left (show y / M + 1 ≤ x / M by omega) hM.le
      linarith
    generalize M * (x / M) = A at *
    generalize M * (y / M) = B at *
    omega

lemma fold_lip (N : ℕ) (hN : 0 < N) (x y : ℤ) :
    |fold N x - fold N y| ≤ |x - y| := by
  have hM : (0 : ℤ) < 2 * (N : ℤ) := by omega
  have bx := emod_bounds N hN x
  have by' := emod_bounds N hN y
  have ex := Int.mul_ediv_add_emod x (2 * (N : ℤ))
  have ey := Int.mul_ediv_add_emod y (2 * (N : ℤ))
  unfold fold
  rcases lt_trichotomy (x / (2 * (N : ℤ))) (y / (2 * (N : ℤ))) with h | h | h
  · have : 2 * (N : ℤ) * (x / (2 * (N : ℤ))) + 2 * (N : ℤ) ≤ 2 * (N : ℤ) * (y / (2 * (N : ℤ))) := by
      have := mul_le_mul_of_nonneg_left (show x / (2 * (N : ℤ)) + 1 ≤ y / (2 * (N : ℤ)) by omega) hM.le
      linarith
    generalize 2 * (N : ℤ) * (x / (2 * (N : ℤ))) = A at *
    generalize 2 * (N : ℤ) * (y / (2 * (N : ℤ))) = B at *
    generalize x % (2 * (N : ℤ)) = rx at *
    generalize y % (2 * (N : ℤ)) = ry at *
    rw [abs_le, abs_eq_neg_self.mpr (by omega)]
    split_ifs <;> constructor <;> omega
  · rw [h] at ex
    generalize 2 * (N : ℤ) * (y / (2 * (N : ℤ))) = B at *
    generalize x % (2 * (N : ℤ)) = rx at *
    generalize y % (2 * (N : ℤ)) = ry at *
    rw [abs_le]
    have : |x - y| = |rx - ry| := by rw [show x - y = rx - ry by omega]
    rw [this]
    rcases abs_cases (rx - ry) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega
  · have : 2 * (N : ℤ) * (y / (2 * (N : ℤ))) + 2 * (N : ℤ) ≤ 2 * (N : ℤ) * (x / (2 * (N : ℤ))) := by
      have := mul_le_mul_of_nonneg_left (show y / (2 * (N : ℤ)) + 1 ≤ x / (2 * (N : ℤ)) by omega) hM.le
      linarith
    generalize 2 * (N : ℤ) * (x / (2 * (N : ℤ))) = A at *
    generalize 2 * (N : ℤ) * (y / (2 * (N : ℤ))) = B at *
    generalize x % (2 * (N : ℤ)) = rx at *
    generalize y % (2 * (N : ℤ)) = ry at *
    rw [abs_le, abs_eq_self.mpr (by omega)]
    split_ifs <;> constructor <;> omega

lemma shift_emod (N : ℕ) (hN : 0 < N) (x : ℤ) :
    (x + N) % (2 * (N : ℤ)) = if x % (2 * (N : ℤ)) < N then x % (2 * (N : ℤ)) + N
      else x % (2 * (N : ℤ)) - N := by
  have hM : (0 : ℤ) < 2 * (N : ℤ) := by omega
  have bx := emod_bounds N hN x
  rw [Int.add_emod, Int.emod_eq_of_lt (show (0 : ℤ) ≤ N by omega) (show (N : ℤ) < 2 * N by omega)]
  split_ifs with h
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [show x % (2 * (N : ℤ)) + N = (x % (2 * (N : ℤ)) - N) + 2 * N * 1 by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

end OMAmo37529H2

open OMAmo37529H2

theorem OMA.solution : OMA.R_mo_37529_R1.H2 := by
  intro lam N hlam hN
  have hN0 : 0 < N := by omega
  refine ⟨fun x => ⟨(fold N x).toNat, by have := fold_bounds N hN0 x; omega⟩, ?_, ?_⟩
  · intro x y
    have hx := fold_bounds N hN0 x
    have hy := fold_bounds N hN0 y
    have hl := fold_lip N hN0 x y
    simp only
    rw [abs_le] at hl
    rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hl <;> omega
  · intro x y hxy
    have hM : (0 : ℤ) < 2 * (N : ℤ) := by omega
    have hx := fold_bounds N hN0 x
    have hy := fold_bounds N hN0 y
    have bx := emod_bounds N hN0 x
    have by' := emod_bounds N hN0 y
    simp only
    constructor
    · intro h1 h2
      apply same_block _ hM lam x y hxy
      all_goals
        revert h1 h2 hx hy
        unfold fold
        split_ifs <;> omega
    · intro h1 h2
      apply same_block _ hM lam (x + N) (y + N) (by rw [show x + N - (y + N) = x - y by ring]; exact hxy)
      all_goals
        rw [shift_emod N hN0]
        revert h1 h2 hx hy
        unfold fold
        split_ifs <;> omega
