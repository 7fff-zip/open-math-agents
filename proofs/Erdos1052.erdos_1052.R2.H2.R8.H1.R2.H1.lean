import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R8.H1.R2.H1: a prime dividing 2 ^ a + 1 is not 7 mod 8: -1 is a square for even a and -2 is a square for odd a

namespace OMA.P_Erdos1052_notseven

-- If p | 2 ^ a + 1 then 2 ^ a = -1 mod p: for even a, -1 is a square (p is 1 mod 4); for odd a, -2 is a square (p is 1 or 3 mod 8).
theorem notseven : ∀ a p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 8 ≠ 7 := by
  intro a p hp hd
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    norm_num
  have h : (2 : ZMod p) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by rw [← pow_add, ← hk, h]⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2 ^ (k + 1), ?_⟩
      rw [← pow_add]
      have e : k + 1 + (k + 1) = a + 1 := by omega
      rw [e, pow_succ, h]
      norm_num
    have := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
    omega

end OMA.P_Erdos1052_notseven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2.H1 :=
  OMA.P_Erdos1052_notseven.notseven
