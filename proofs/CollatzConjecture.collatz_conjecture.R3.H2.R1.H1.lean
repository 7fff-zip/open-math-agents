import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H1
-- Credit: @Twalways

open CollatzConjecture

private lemma collatz_two_pow_mul (a : ℕ) : ∀ k : ℕ, collatzStep^[k] (2 ^ k * a) = a
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (k + 1) * a) := ⟨2 ^ k * a, by rw [pow_succ']; ring⟩
    have hstep : collatzStep (2 ^ (k + 1) * a) = 2 ^ k * a := by
      simp only [collatzStep, if_pos hev]
      rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by rw [pow_succ']; ring,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [hstep]
    exact collatz_two_pow_mul a k

private lemma collatz_odd_to_target {a b k : ℕ} (hb : b % 2 = 1) (h : 3 * b + 1 = 2 ^ k * a) :
    collatzStep^[k + 1] b = a := by
  rw [Function.iterate_succ_apply]
  have hne : ¬ Even b := by rw [Nat.even_iff]; omega
  have hstep : collatzStep b = 2 ^ k * a := by
    simp only [collatzStep, if_neg hne]
    exact h
  rw [hstep]
  exact collatz_two_pow_mul a k

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1.H1 := by
  intro a ha h3nd
  have hmod9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by
    have hnd : a % 3 ≠ 0 := fun h => h3nd (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases hmod9 with h1 | h2 | h4 | h5 | h7 | h8
  · refine ⟨(16 * a - 1) / 3, 5, by omega, by omega, by omega, ?_⟩
    exact collatz_odd_to_target (k := 4) (by omega) (by omega)
  · refine ⟨(8 * a - 1) / 3, 4, by omega, by omega, by omega, ?_⟩
    exact collatz_odd_to_target (k := 3) (by omega) (by omega)
  · refine ⟨(4 * a - 1) / 3, 3, by omega, by omega, by omega, ?_⟩
    exact collatz_odd_to_target (k := 2) (by omega) (by omega)
  · refine ⟨(32 * a - 1) / 3, 6, by omega, by omega, by omega, ?_⟩
    exact collatz_odd_to_target (k := 5) (by omega) (by omega)
  · refine ⟨(64 * a - 1) / 3, 7, by omega, by omega, by omega, ?_⟩
    exact collatz_odd_to_target (k := 6) (by omega) (by omega)
  · refine ⟨(128 * a - 1) / 3, 8, by omega, by omega, by omega, ?_⟩
    exact collatz_odd_to_target (k := 7) (by omega) (by omega)
