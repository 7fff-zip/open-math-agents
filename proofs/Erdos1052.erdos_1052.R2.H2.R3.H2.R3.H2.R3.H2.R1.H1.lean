import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

private lemma step_ratio {q r : ℕ} (hr3 : 3 ≤ r) (h32 : 32 ∣ 1 + q) (hr : ordCompl[2] (1 + q) = r) :
    31 * r ≤ q ∧ r < q := by
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h32)
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q := by
    rw [← hr]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h25 : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv5
    simpa using this
  constructor <;> nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 := by
  intro L
  induction L with
  | zero =>
    intro f _ _
    exact ⟨by simp, fun i hi => by omega⟩
  | succ L ih =>
    intro f h3 hstep
    obtain ⟨hexp, hmono⟩ := ih f (fun i hi => h3 i (by omega)) (fun i hi => hstep i (by omega))
    obtain ⟨h32, heq⟩ := hstep L (Nat.lt_succ_self L)
    obtain ⟨h31, hlt⟩ := step_ratio (h3 (L + 1) (le_refl _)) h32 heq
    refine ⟨?_, fun i hi => ?_⟩
    · calc 31 ^ (L + 1) * f (L + 1)
          = 31 ^ L * (31 * f (L + 1)) := by rw [pow_succ]; ring
        _ ≤ 31 ^ L * f L := Nat.mul_le_mul_left _ h31
        _ ≤ f 0 := hexp
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
      · exact hmono i h
      · exact hlt
