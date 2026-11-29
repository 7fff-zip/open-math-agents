import OMAStatements.S_mo_164253
import Mathlib

open scoped BigOperators

namespace OMA.MO164253

open OMA.S_mo_164253

private theorem alternating_interval_norm (i n : ℕ) :
    ‖∑ j ∈ Finset.Icc i n, (-1 : ℝ) ^ j‖ ≤ 1 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [pow_add, ← Finset.mul_sum, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h := geom_sum_mul (-1 : ℝ) (n + 1 - i)
  have hp : ‖(-1 : ℝ) ^ (n + 1 - i)‖ = 1 := by simp
  rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hp
  rcases hp with hp | hp <;> rw [hp] at h <;>
    rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

private theorem convolution_alternating (n : ℕ) :
    convolution (fun j => (-1 : ℝ) ^ j) n = ((n : ℝ) + 1) * (-1 : ℝ) ^ n := by
  unfold convolution
  calc
    _ = ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (-1 : ℝ) ^ n := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    _ = _ := by simp

private theorem second_alternating_norm (n : ℕ) (hn : 2 ≤ n) :
    ‖secondDifference (fun j => (-1 : ℝ) ^ j) n‖ = 4 * (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold secondDifference
  rw [show 2 + k - 2 = k by omega, show 2 + k - 1 = k + 1 by omega]
  simp only [convolution_alternating, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have h : ((k : ℝ) + 1) * (-1 : ℝ) ^ k - 2 * (((k : ℝ) + 1 + 1) * (-1 : ℝ) ^ (k + 1)) +
      (2 + (k : ℝ) + 1) * (-1 : ℝ) ^ (2 + k) = 4 * (2 + (k : ℝ)) * (-1 : ℝ) ^ k := by
    rw [pow_succ, pow_add]
    ring
  rw [h, norm_mul, Real.norm_of_nonneg (show 0 ≤ 4 * (2 + (k : ℝ)) by positivity)]
  simp

private theorem main : (∀ (α β : ℝ), 0 < α → 0 < β → ∀ f : ℕ → ℝ,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * ((n : ℝ) + 1) ^ α) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ i n, ‖∑ j ∈ Finset.Icc i n, f j‖ ≤ D * ((n : ℝ) + 1) ^ β) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      ‖secondDifference f n‖ ≤ K * ((n : ℝ) + 1) ^ (2 * min α β + 1)) ∧
  (∃ f : ℕ → ℝ,
    (∀ n, ‖f n‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
    (∀ i n, ‖∑ j ∈ Finset.Icc i n, f j‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
    ¬ ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ‖secondDifference f n‖ ≤ K * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
  constructor
  · intro α β hα hβ f ⟨C, hC, hpoint⟩ ⟨D, hD, hinterval⟩
    have hdiag (j : ℕ) : ‖f j‖ ≤ D * ((j : ℝ) + 1) ^ β := by
      simpa using hinterval j j
    have hamp (j : ℕ) : ‖f j‖ ≤ (C + D) * ((j : ℝ) + 1) ^ min α β := by
      rcases le_total α β with hab | hba
      · rw [min_eq_left hab]
        exact (hpoint j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · rw [min_eq_right hba]
        exact (hdiag j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine ⟨4 * (C + D) ^ 2, by positivity, ?_⟩
    intro n _
    let t := min α β
    have ht : 0 ≤ t := le_min hα.le hβ.le
    let M := (C + D) * ((n : ℝ) + 1) ^ t
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hMn (i : ℕ) (hi : i ≤ n) : ‖f i‖ ≤ M :=
      (hamp i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hi) ht) (by linarith))
    have hconv (m : ℕ) (hm : m ≤ n) : ‖convolution f m‖ ≤ ((n : ℝ) + 1) * M ^ 2 := by
      unfold convolution
      calc
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ‖f p.1 * f p.2‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal m, M ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [norm_mul, pow_two]
          exact mul_le_mul (hMn p.1 (by omega)) (hMn p.2 (by omega)) (norm_nonneg _) hM
        _ = ((m : ℝ) + 1) * M ^ 2 := by simp
        _ ≤ ((n : ℝ) + 1) * M ^ 2 := by gcongr
    calc
      ‖secondDifference f n‖ ≤ ‖convolution f (n - 2)‖ +
          2 * ‖convolution f (n - 1)‖ + ‖convolution f n‖ := by
        unfold secondDifference
        grw [norm_add_le, norm_sub_le]
        simp [norm_mul]
      _ ≤ 4 * (((n : ℝ) + 1) * M ^ 2) := by
        linarith [hconv (n - 2) (Nat.sub_le ..), hconv (n - 1) (Nat.sub_le ..), hconv n le_rfl]
      _ = _ := by
        change _ = 4 * (C + D) ^ 2 * ((n : ℝ) + 1) ^ (2 * t + 1)
        rw [show 2 * t + 1 = t + t + 1 by ring, Real.rpow_add_one (by positivity),
          Real.rpow_add (by positivity)]
        dsimp [M]
        ring
  · refine ⟨fun n => (-1 : ℝ) ^ n, ?_, ?_, ?_⟩
    · intro n
      simp only [norm_pow, norm_neg, norm_one, one_pow]
      exact Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by norm_num)
    · intro i n
      exact (alternating_interval_norm i n).trans (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by norm_num))
    · rintro ⟨K, hK⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (max K 2)
      have hmK : K < (m : ℝ) := (le_max_left ..).trans_lt hm
      have hm2 : 2 < (m : ℝ) := (le_max_right ..).trans_lt hm
      have hmnat : 2 < m := by exact_mod_cast hm2
      let n := m ^ 2 - 1
      have hm_sq : 3 ≤ m ^ 2 := by nlinarith
      have hn : 2 ≤ n := by dsimp [n]; omega
      have hncast : (n : ℝ) + 1 = (m : ℝ) ^ 2 := by
        exact_mod_cast (show n + 1 = m ^ 2 by dsimp [n]; omega)
      have h := hK n hn
      rw [second_alternating_norm n hn, ← Real.sqrt_eq_rpow, hncast,
        Real.sqrt_sq (Nat.cast_nonneg m)] at h
      have hlt := mul_lt_mul_of_pos_right hmK (show 0 < (m : ℝ) by positivity)
      nlinarith [sq_nonneg ((m : ℝ) - 2)]

end OMA.MO164253

theorem OMA.solution : type_of% @OMA.S_mo_164253.main := OMA.MO164253.main
