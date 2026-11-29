import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3

/-!
# Shorter proof of `Erdos396.erdos_396.R4.H2.R3.H1`
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3.H1 := by
  intro k
  let D := (k + 1).factorial ^ (k + 1)
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  refine ⟨D, hD, fun a hrun => ?_⟩
  let q := (a + k + 1) / D + 1
  let n := D * q - 1
  have hDq : a + k + 1 < D * q ∧ D * q ≤ a + k + 1 + D := by
    have h1 := Nat.div_add_mod (a + k + 1) D
    have h2 := Nat.mod_lt (a + k + 1) hD
    dsimp [q]; rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨n, by omega, by omega, fun p hp hpk => ?_, fun p hp hkp i hik => ?_⟩
  · have h1 : n + 1 = D * q := by omega
    rw [h1]
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) (k + 1)).trans (dvd_mul_right D q)
  · by_cases hpd : p ∣ n - i
    · have hm_pos : 0 < n - i := by omega
      have hrun_m : (n - i) ∣ (n - i).centralBinom := by
        simpa [show a + (n - i - a - 1) + 1 = n - i by omega] using hrun (n - i - a - 1) (by omega)
      have hbase : (n - i).factorization p ≤ (n - i).centralBinom.factorization p :=
        (Nat.factorization_le_iff_dvd hm_pos.ne' (Nat.centralBinom_pos _).ne').mpr hrun_m p
      have hstep : ∀ d ≤ i, (n - i).centralBinom.factorization p ≤ (n - i + d).centralBinom.factorization p := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hndvd : ¬ p ∣ (n - i + d + 1) := by
            intro h
            have hle : p ≤ d + 1 := Nat.le_of_dvd (by omega) (by
              simpa [show n - i + d + 1 - (n - i) = d + 1 by omega] using Nat.dvd_sub h hpd)
            omega
          have hrec := Nat.succ_mul_centralBinom_succ (n - i + d)
          have h1 : ((n - i + d + 1) * (n - i + d + 1).centralBinom).factorization p =
              (n - i + d + 1).centralBinom.factorization p := by
            rw [Nat.factorization_mul (by omega) (Nat.centralBinom_pos _).ne']
            simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
          have h2 : (n - i + d).centralBinom.factorization p ≤
              (2 * (2 * (n - i + d) + 1) * (n - i + d).centralBinom).factorization p := by
            rw [Nat.factorization_mul (by omega) (Nat.centralBinom_pos _).ne']
            simp
          have h3 : (n - i + d).centralBinom.factorization p ≤ (n - i + d + 1).centralBinom.factorization p := by
            rw [← h1, hrec]; exact h2
          exact (ih (by omega)).trans h3
      exact hbase.trans (by simpa [Nat.sub_add_cancel (by omega : i ≤ n)] using hstep i le_rfl)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
