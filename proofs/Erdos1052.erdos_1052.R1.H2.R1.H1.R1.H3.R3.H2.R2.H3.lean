import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2
import Mathlib

namespace E1052W46904H1

lemma pow_mod_four_of_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) : (p ^ e) % 4 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

lemma sq_pow_mod_four_of_odd {p : ℕ} (hodd : p % 2 = 1) (k : ℕ) : (p ^ (k + k)) % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hexp : k + 1 + (k + 1) = (k + k) + 2 := by omega
    have hsq : (p * p) % 4 = 1 := by
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hp4 with h | h <;> rw [h]
    rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, hsq]

end E1052W46904H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2.H3 := by
  intro p e hp hp2 hcond
  have hodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  have hmod1 : (p ^ e) % 4 = 1 := by
    rcases hcond with ⟨k, rfl⟩ | hp4
    · exact E1052W46904H1.sq_pow_mod_four_of_odd hodd k
    · exact E1052W46904H1.pow_mod_four_of_one hp4 e
  have hne0 : 1 + p ^ e ≠ 0 := by omega
  have hdvd2 : 2 ∣ 1 + p ^ e := by omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hne0).mp hdvd2
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 :=
    fun h2 => hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h2)
  omega
