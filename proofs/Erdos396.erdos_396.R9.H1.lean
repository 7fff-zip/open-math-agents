import OMAReductions.R_Erdos396_erdos_396_R9
import Mathlib

-- Step Erdos396.erdos_396.R9.H1: hypothesis H1 of reduction Erdos396.erdos_396.R9
-- Credit: @futurum-dev

/-! Divisibility is the comparison of all p-adic valuations. At p = 2 the valuation of the falling
factorial is the sum of the valuations of its factors, and Legendre in digit-sum form gives
v_2 C(2n, n) = 2 s_2(n) - s_2(2n) = s_2(n), since doubling prepends a zero binary digit. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9.H1 := by
  intro k n hkn
  have hpos : 0 < n := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hD2 : (n.descFactorial (k + 1)).factorization 2
      = ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
      Finsupp.finset_sum_apply]
    exact Finset.sum_congr rfl (fun i _ => Nat.factorization_def _ Nat.prime_two)
  have hC2 : n.centralBinom.factorization 2 = (Nat.digits 2 n).sum := by
    have hkey := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 2 * n)
      (by omega)
    have e : 2 * n - n = n := by omega
    have hdig : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
      have h := Nat.digits_base_pow_mul (b := 2) (k := 1) (m := n) (by norm_num) hpos
      rw [pow_one] at h
      rw [h]
      simp
    rw [e, hdig, ← Nat.centralBinom_eq_two_mul_choose] at hkey
    rw [Nat.factorization_def _ Nat.prime_two]
    omega
  constructor
  · rintro ⟨h2, hodd⟩
    rw [← Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    intro p
    by_cases hp : p.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
    by_cases hp2 : p = 2
    · subst hp2
      rw [hD2, hC2]
      exact h2
    · exact hodd p hp hp2
  · intro hdvd
    have hle := (Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)).mpr hdvd
    refine ⟨?_, fun p _ _ => hle p⟩
    have h := hle 2
    rwa [hD2, hC2] at h
