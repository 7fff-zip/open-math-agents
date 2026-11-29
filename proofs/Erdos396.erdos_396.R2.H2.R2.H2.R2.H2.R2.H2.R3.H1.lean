import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3
-- Credit: @futurum-dev

/-! A prime dividing the falling factorial n (n - 1) ... (n - k) divides one factor n - i with i <= k
(induction on k); then n = i + p c with i <= k < p, so n % p = i. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro n p k hp hkp hkn hdvd
  have key : ∀ k : ℕ, p ∣ n.descFactorial (k + 1) → ∃ i, i ≤ k ∧ p ∣ n - i := by
    intro k
    induction k with
    | zero =>
      intro h
      refine ⟨0, le_refl _, ?_⟩
      simpa [Nat.descFactorial_succ] using h
    | succ k ih =>
      intro h
      rw [Nat.descFactorial_succ] at h
      rcases (hp.dvd_mul).1 h with h1 | h1
      · exact ⟨k + 1, le_refl _, h1⟩
      · obtain ⟨i, hi, hd⟩ := ih h1
        exact ⟨i, by omega, hd⟩
  obtain ⟨i, hi, c, hc⟩ := key k hdvd
  have hn : n = i + p * c := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact hi
