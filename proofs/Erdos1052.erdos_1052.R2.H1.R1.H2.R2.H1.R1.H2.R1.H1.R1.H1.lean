import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1: an odd prime q dividing 1 + r ^ e has 2 ^ (v2(e) + 1) dividing q - 1 (order of r mod q)

namespace OMA.P_Erdos1052_dyad

-- q odd prime dividing 1 + r ^ e: the order d of r mod q divides 2 e but not e, so 2 ^ (v2(e) + 1) divides d, which divides q - 1.
theorem dyad : ∀ q r e : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ e →
    1 ≤ e ∧ ¬ (q ∣ r) ∧ 2 ^ (e.factorization 2 + 1) ∣ q - 1 := by
  intro q r e hq hq2 hd
  haveI := Fact.mk hq
  have hq2le := hq.two_le
  have he : 1 ≤ e := by
    by_contra h
    have h0 : e = 0 := by omega
    subst h0
    rw [pow_zero] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hqr : ¬ q ∣ r := by
    intro h
    have h1 : q ∣ r ^ e := dvd_pow h (by omega)
    have h2 : q ∣ 1 := (Nat.dvd_add_left h1).mp hd
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  refine ⟨he, hqr, ?_⟩
  have hx : (r : ZMod q) ^ e = -1 := by
    have h : ((1 + r ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_right h
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    have h3 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hx0 : (r : ZMod q) ≠ 0 := fun h => hqr ((ZMod.natCast_eq_zero_iff r q).mp h)
  have hoq : orderOf (r : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have ho2 : orderOf (r : ZMod q) ∣ 2 * e :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hx]; norm_num)
  have hon : ¬ orderOf (r : ZMod q) ∣ e := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hx] at h1
    exact hne h1
  generalize orderOf (r : ZMod q) = d at hoq ho2 hon
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at ho2
    have := zero_dvd_iff.mp ho2
    omega
  have he0 : e ≠ 0 := by omega
  have key : ∀ s, d.factorization s ≤ (if 2 = s then 1 else 0) + e.factorization s := by
    intro s
    have hle := (Nat.factorization_le_iff_dvd hd0 (by omega)).mpr ho2 s
    rw [Nat.factorization_mul two_ne_zero he0, Finsupp.add_apply, Nat.prime_two.factorization,
      Finsupp.single_apply] at hle
    exact hle
  have hpow : 2 ^ (e.factorization 2 + 1) ∣ d := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hd0]
    by_contra hlt
    apply hon
    rw [← Nat.factorization_le_iff_dvd hd0 he0]
    intro s
    by_cases hs : 2 = s
    · subst hs
      omega
    · have ks := key s
      rw [if_neg hs, zero_add] at ks
      exact ks
  exact hpow.trans hoq

end OMA.P_Erdos1052_dyad

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos1052_dyad.dyad
