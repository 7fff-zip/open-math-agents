import OMAStatements.S_mo_426978
import Mathlib

open OMA.S_mo_426978

-- No such constant exists: the Rudin-Shapiro polynomials. `P₀ = Q₀ = 1`,
-- `P_{k+1} = P_k + z^{2^k} Q_k`, `Q_{k+1} = P_k - z^{2^k} Q_k`. All their `2^k` coefficients are
-- `±1`, and by the parallelogram law `|P_k|² + |Q_k|² ≤ 2^{k+1}` on the closed unit disc. For
-- `k = 2m+1` this gives `‖P_k‖_∞ ≤ 2^{m+1}`, while the truncated coefficient sum is
-- `2^{2m+1} - 1`, which exceeds `C 2^{m+1}` once `2^m > C + 1`.

namespace OMA.P_mo_426978

/-- Coefficients of the Rudin-Shapiro pair. -/
def rs : ℕ → (ℕ → ℂ) × (ℕ → ℂ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k + 1 => (fun j => if j < 2 ^ k then (rs k).1 j else (rs k).2 (j - 2 ^ k),
      fun j => if j < 2 ^ k then (rs k).1 j else -(rs k).2 (j - 2 ^ k))

theorem norm_rs (k j : ℕ) : ‖(rs k).1 j‖ = 1 ∧ ‖(rs k).2 j‖ = 1 := by
  induction k generalizing j with
  | zero => simp [rs]
  | succ k ih =>
    simp only [rs]
    split_ifs
    · exact ⟨(ih j).1, (ih j).1⟩
    · exact ⟨(ih _).2, by rw [norm_neg]; exact (ih _).2⟩

/-- `P_k(z)` and `Q_k(z)`. -/
noncomputable def evP (k : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (2 ^ k), (rs k).1 j * z ^ j
noncomputable def evQ (k : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (2 ^ k), (rs k).2 j * z ^ j

theorem evP_succ (k : ℕ) (z : ℂ) : evP (k + 1) z = evP k z + z ^ (2 ^ k) * evQ k z := by
  unfold evP evQ
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [rs, if_pos hj]
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : ¬ (2 ^ k + j < 2 ^ k) := by omega
    simp only [rs, if_neg h1, Nat.add_sub_cancel_left, pow_add]
    ring

theorem evQ_succ (k : ℕ) (z : ℂ) : evQ (k + 1) z = evP k z - z ^ (2 ^ k) * evQ k z := by
  unfold evP evQ
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [rs, if_pos hj]
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : ¬ (2 ^ k + j < 2 ^ k) := by omega
    simp only [rs, if_neg h1, Nat.add_sub_cancel_left, pow_add]
    ring

theorem bound (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖evP k z‖ ^ 2 + ‖evQ k z‖ ^ 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [evP, evQ, rs]; norm_num
  | succ k ih =>
    rw [evP_succ, evQ_succ, parallelogram_law_with_norm ℂ, norm_mul, norm_pow]
    have hw : ‖z‖ ^ (2 ^ k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have hq : (‖z‖ ^ (2 ^ k) * ‖evQ k z‖) ^ 2 ≤ ‖evQ k z‖ ^ 2 := by
      rw [mul_pow]
      have h0 : 0 ≤ ‖z‖ ^ (2 ^ k) := pow_nonneg (norm_nonneg _) _
      have : (‖z‖ ^ (2 ^ k)) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg h0 0 |>.trans_eq' rfl |> fun _ => h0) hw
      nlinarith [sq_nonneg ‖evQ k z‖]
    rw [pow_succ 2 (k + 1)]
    nlinarith

end OMA.P_mo_426978

open OMA.P_mo_426978

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426978.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C + 1 < (2 : ℝ) ^ m := pow_unbounded_of_one_lt (C + 1) one_lt_two
  set k := 2 * m + 1 with hk
  have hpos : 0 < 2 ^ k := by positivity
  have hM : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖∑ j ∈ Finset.range ((2 ^ k - 1) + 1), (rs k).1 j * z ^ j‖ ≤ (2 : ℝ) ^ (m + 1) := by
    intro z hz
    rw [Nat.sub_add_cancel hpos]
    have hb := bound k z hz
    have hk2 : (2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, hk]; ring_nf
    have hP : ‖evP k z‖ ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      nlinarith [sq_nonneg ‖evQ k z‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hP
  have h1 := h (2 ^ k - 1) (rs k).1 _ hM
  have hsum : ∑ j ∈ Finset.Icc 1 (2 ^ k - 1), ‖(rs k).1 j‖ = ((2 ^ k - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun j _ => (norm_rs k j).1)]
    simp
  rw [hsum] at h1
  have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
  rw [hcast] at h1
  have e1 : (2 : ℝ) ^ k = 2 * ((2 : ℝ) ^ m) ^ 2 := by rw [hk]; ring
  have e2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  rw [e1, e2] at h1
  have ht : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith [mul_pos (sub_pos.2 hm) ht]
