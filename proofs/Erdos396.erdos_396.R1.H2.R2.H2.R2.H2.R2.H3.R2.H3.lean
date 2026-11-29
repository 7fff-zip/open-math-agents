import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2
import Mathlib

namespace OMA.Fable

theorem carry_of_pow_dvd (p n L j : ℕ) (hp : 2 ≤ p) (hL : p ^ L ∣ n + 1) (h1 : 1 ≤ j)
    (h2 : j ≤ L) : p ^ j ≤ 2 * (n % p ^ j) := by
  have hpos : 0 < p ^ j := Nat.pow_pos (by omega)
  have h3 : 2 ≤ p ^ j := le_trans hp (Nat.le_self_pow (by omega) p)
  obtain ⟨c, hc⟩ := (pow_dvd_pow p h2).trans hL
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
    rcases c with _ | c'
    · simp at hc
    · exact ⟨c', rfl⟩
  have hn : n = p ^ j * c' + (p ^ j - 1) := by
    rw [Nat.mul_succ] at hc
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hn, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp _ hL j hj
  rw [Finset.mem_Icc] at hj
  exact OMA.Fable.carry_of_pow_dvd p n L j hp.two_le hL hj.1 hj.2
