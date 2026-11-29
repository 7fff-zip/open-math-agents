import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R2.H2.R2
-- Credit: @futurum-dev

/-! Every prime p <= 2k + 2 has p^(k+1) dividing M, hence n + 1 = m M. Since 2^(k+1) divides M and
M > 0, n + 1 >= 2^(k+1) > k + 1. For a prime k + 1 < p <= 2k + 2 and i <= k, p divides n + 1 = (n - i) + (i + 1)
but not i + 1 (0 < i + 1 < p), so p does not divide n - i. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2.H1 := by
  intro k m hm
  intro M n
  have hdvdM : ∀ p : ℕ, p.Prime → p ≤ 2 * k + 2 → p ^ (k + 1) ∣ M := by
    intro p hp hle
    exact Finset.dvd_prod_of_mem (fun p => p ^ (k + 1))
      (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.one_lt.le, hle⟩, hp⟩)
  have hMpos : 0 < M := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Finset.mem_filter.1 hp).2.pos _
  have hmM : 0 < m * M := Nat.mul_pos hm hMpos
  have hn1 : n + 1 = m * M := Nat.sub_add_cancel hmM
  have h2 : 2 ^ (k + 1) ≤ M := Nat.le_of_dvd hMpos (hdvdM 2 Nat.prime_two (by omega))
  have hMm : M ≤ m * M := Nat.le_mul_of_pos_left M hm
  have hk2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp hle
    rw [hn1]
    exact Dvd.dvd.mul_left (hdvdM p hp (by omega)) m
  · intro p hp hlt hle i hi
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hp1 : p ∣ n + 1 := by
      rw [hn1]
      exact Dvd.dvd.mul_left (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) (hdvdM p hp hle)) m
    have hsum : n + 1 = (n - i) + (i + 1) := by omega
    rw [hsum] at hp1
    have := (Nat.dvd_add_right hd).1 hp1
    have := Nat.le_of_dvd (by omega) this
    omega
