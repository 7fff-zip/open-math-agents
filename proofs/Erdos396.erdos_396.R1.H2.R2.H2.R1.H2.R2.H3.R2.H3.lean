import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2
-- Credit: @mattdorman

namespace OMA.MD_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H3

theorem hD : ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j) := by
  intro n p L hp hn hdvd j hj
  rw [Finset.mem_Icc] at hj
  have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  have hmod : n % p ^ j = p ^ j - 1 := by
    obtain ⟨c, hc⟩ := hpj
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; omega
      · exact h
    have : n = p ^ j * (c - 1) + (p ^ j - 1) := by
      have : p ^ j * c = p ^ j * (c - 1) + p ^ j := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [this, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]; omega

end OMA.MD_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H3 := OMA.MD_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H3.hD
