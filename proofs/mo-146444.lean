import OMAStatements.S_mo_146444
import Mathlib

open scoped BigOperators Matrix

namespace OMA.MO146444

open OMA.S_mo_146444

private theorem power_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, 0 ≤ M i j) (m : ℕ) (i j : Fin n) : 0 ≤ (M ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (h k j))

private theorem stationary_powerSum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} (h : p ᵥ* M = p) (N : ℕ) (j : Fin n) :
    (∑ i, p i * powerSum M N i j) = ((N : ℝ) + 1) * p j := by
  have hp (m : ℕ) : p ᵥ* (M ^ m) = p := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]
  have hsum (m : ℕ) : (∑ i, p i * (M ^ m) i j) = p j := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun (hp m) j
  simp only [powerSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hsum]

private theorem main : ∀ (n : ℕ), 0 < n → ∀ (P Q : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ),
    transition P → transition Q → irreducible P → irreducible Q →
    stationary P p → stationary Q q →
    (∃ (N : ℕ) (c B : ℝ), 0 < c ∧ 0 < B ∧
      (∀ i j, c ≤ powerSum Q N i j) ∧ (∀ i j, powerSum P N i j ≤ B)) ∧
    (∀ (N : ℕ) (c B : ℝ), 0 < c → 0 < B →
      (∀ i j, c ≤ powerSum Q N i j) → (∀ i j, powerSum P N i j ≤ B) →
      divergence p q ≤ Real.log (B / c)) := by
  classical
  intro n hn P Q p q _ hQ _ hreach hp hq
  constructor
  · choose steps hsteps using hreach
    let N := ∑ ij : Fin n × Fin n, steps ij.1 ij.2
    have hpos (i j : Fin n) : 0 < powerSum Q N i j := by
      have hsize : steps i j ≤ N :=
        Finset.single_le_sum (f := fun ij : Fin n × Fin n => steps ij.1 ij.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
      have hterm : (Q ^ steps i j) i j ≤ powerSum Q N i j :=
        Finset.single_le_sum (fun m _ => power_nonneg hQ.1 m i j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hsize))
      exact (hsteps i j).trans_le hterm
    let entries : Finset (Fin n × Fin n) := Finset.univ
    have hentries : entries.Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    obtain ⟨ij, _, hsmall⟩ := entries.exists_min_image (fun ij => powerSum Q N ij.1 ij.2) hentries
    let B := 1 + ∑ ij : Fin n × Fin n, |powerSum P N ij.1 ij.2|
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨N, powerSum Q N ij.1 ij.2, B, hpos ij.1 ij.2, hB, ?_, ?_⟩
    · intro i j
      exact hsmall (i, j) (Finset.mem_univ _)
    · intro i j
      have hle : |powerSum P N i j| ≤ ∑ ij : Fin n × Fin n, |powerSum P N ij.1 ij.2| :=
        Finset.single_le_sum (f := fun ij : Fin n × Fin n => |powerSum P N ij.1 ij.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
      exact (le_abs_self _).trans (hle.trans (by dsimp [B]; linarith))
  · intro N c B hc hB hlow hhigh
    have hN : 0 < (N : ℝ) + 1 := by positivity
    have hqbound (j : Fin n) : c / ((N : ℝ) + 1) ≤ q j := by
      apply (div_le_iff₀ hN).mpr
      rw [mul_comm, ← stationary_powerSum hq.2.2 N j]
      calc
        c = ∑ i, q i * c := by rw [← Finset.sum_mul, hq.2.1, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlow i j) (hq.1 i))
    have hpbound (j : Fin n) : p j ≤ B / ((N : ℝ) + 1) := by
      apply (le_div_iff₀ hN).mpr
      rw [mul_comm, ← stationary_powerSum hp.2.2 N j]
      calc
        _ ≤ ∑ i, p i * B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hhigh i j) (hp.1 i))
        _ = B := by rw [← Finset.sum_mul, hp.2.1, one_mul]
    unfold divergence
    calc
      _ ≤ ∑ j, p j * Real.log (B / c) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hz : p j = 0
        · simp [hz]
        have hpp : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm hz)
        have hqp : 0 < q j := (div_pos hc hN).trans_le (hqbound j)
        have hratio : p j / q j ≤ B / c := by
          calc
            _ ≤ (B / ((N : ℝ) + 1)) / q j := div_le_div_of_nonneg_right (hpbound j) hqp.le
            _ ≤ (B / ((N : ℝ) + 1)) / (c / ((N : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (div_pos hc hN) (hqbound j)
            _ = _ := by field_simp
        have hlog := Real.log_le_log (div_pos hpp hqp) hratio
        rw [Real.log_div hpp.ne' hqp.ne'] at hlog
        exact mul_le_mul_of_nonneg_left hlog hpp.le
      _ = _ := by rw [← Finset.sum_mul, hp.2.1, one_mul]

end OMA.MO146444

theorem OMA.solution : type_of% @OMA.S_mo_146444.main := OMA.MO146444.main
