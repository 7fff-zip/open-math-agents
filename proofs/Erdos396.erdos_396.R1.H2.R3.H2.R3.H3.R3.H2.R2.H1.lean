import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R2.H1: the low Kummer terms of C(2n, n) at a prime
-- dividing n - i. Write v = v_p(n - i), so 1 <= v and p ^ v <= n - i <= 2n, hence v <= log_p (2n).
-- For 1 <= j <= v put n = i + p ^ j m: then floor(2n / p ^ j) = floor(2i / p ^ j) + 2m and
-- floor(n / p ^ j) = m because i < p <= p ^ j, so the j-th term is floor(2i / p ^ j), which is
-- floor(2i / p) for j = 1 and 0 for j >= 2 since 2i < 2p <= p ^ 2. Splitting the range at v gives
-- the identity.

namespace OMAStepE396KummerSplit

open Finset

/-- For `1 ≤ j` with `p ^ j ∣ n - i` and `i < p`, the `j`-th carry term equals `2 i / p ^ j`. -/
theorem term_low (p n i j : ℕ) (hp : 1 < p) (hip : i < p) (hin : i ≤ n) (hj : 1 ≤ j)
    (hdvd : p ^ j ∣ n - i) : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * i) / p ^ j := by
  obtain ⟨m, hm⟩ := hdvd
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hn : n = i + p ^ j * m := by omega
  have hi : i / p ^ j = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le hip (Nat.le_self_pow (by omega) p))
  have h1 : n / p ^ j = m := by
    rw [hn, Nat.add_mul_div_left _ _ hpj, hi, zero_add]
  have h2 : (2 * n) / p ^ j = (2 * i) / p ^ j + 2 * m := by
    rw [hn, show 2 * (i + p ^ j * m) = 2 * i + p ^ j * (2 * m) by ring,
      Nat.add_mul_div_left _ _ hpj]
  rw [h1, h2]
  exact Nat.add_sub_cancel _ _

theorem two_i_div (p i j : ℕ) (hp : 2 ≤ p) (hip : i < p) (hj : 2 ≤ j) : (2 * i) / p ^ j = 0 := by
  apply Nat.div_eq_of_lt
  calc 2 * i < 2 * p := by omega
    _ ≤ p * p := Nat.mul_le_mul_right p hp
    _ = p ^ 2 := (sq p).symm
    _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj

theorem main (p k n i : ℕ) (hp : p.Prime) (hkp : k < p) (hik : i ≤ k) (hkn : k < n)
    (hdvd : p ∣ n - i) :
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      (2 * i) / p +
        ∑ j ∈ Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)),
          ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  have hni : 0 < n - i := by omega
  have hv1 : 1 ≤ padicValNat p (n - i) := one_le_padicValNat_of_dvd hni.ne' hdvd
  have hvL : padicValNat p (n - i) ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp1
    calc p ^ padicValNat p (n - i) ≤ n - i := Nat.le_of_dvd hni pow_padicValNat_dvd
      _ ≤ 2 * n := by omega
  have hcongr : ∀ j ∈ Icc 1 (padicValNat p (n - i)),
      (2 * n) / p ^ j - 2 * (n / p ^ j) = if j = 1 then (2 * i) / p else 0 := by
    intro j hj
    obtain ⟨hj1, hjv⟩ := mem_Icc.mp hj
    have hdj : p ^ j ∣ n - i := (pow_dvd_pow p hjv).trans pow_padicValNat_dvd
    rw [term_low p n i j hp1 (by omega) (by omega) hj1 hdj]
    split_ifs with h
    · subst h
      rw [pow_one]
    · exact two_i_div p i j hp.two_le (by omega) (by omega)
  have hlow : ∑ j ∈ Icc 1 (padicValNat p (n - i)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      (2 * i) / p := by
    rw [sum_congr rfl hcongr, sum_ite_eq', if_pos (mem_Icc.mpr ⟨le_rfl, hv1⟩)]
  have hU : Icc 1 (Nat.log p (2 * n)) =
      Icc 1 (padicValNat p (n - i)) ∪ Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)) := by
    ext j
    simp only [mem_union, mem_Icc]
    omega
  have hD : Disjoint (Icc 1 (padicValNat p (n - i)))
      (Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n))) := by
    rw [disjoint_left]
    intro j hj1 hj2
    simp only [mem_Icc] at hj1 hj2
    omega
  rw [hU, sum_union hD, hlow]

end OMAStepE396KummerSplit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R2.H1 := by
  intro p k n i hp hkp hik hkn hdvd
  exact OMAStepE396KummerSplit.main p k n i hp hkp hik hkn hdvd
