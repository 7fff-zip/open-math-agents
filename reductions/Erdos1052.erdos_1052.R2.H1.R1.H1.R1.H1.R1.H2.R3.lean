import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Structural decomposition of the imprimitive repeated odd prime divisors of `2 ^ a + 1` in
Erdos problem 1052. Any imprimitive divisor `p | 2 ^ d + 1` with `d < a` and `d | a` forces
`a / d` to be odd and at least 3, hence `3 * d <= a` and `v2(d) = v2(a)`. This reduces the
global bound to:
1. `H1`: the small-exponent case `a <= 14`, where at most one prime can occur.
2. `H2`: the large-exponent (`15 <= a`) even-multiplicity (`Even (n.factorization p)`) branch.
3. `H3`: the large-exponent (`15 <= a`) odd-multiplicity (`Odd (n.factorization p)`) branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1 hiding H1 H2 main

theorem imprimitive_divisor_props {p a d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha_dvd : p ∣ 2 ^ a + 1) (hd_lt : d < a) (hd_dvd : d ∣ a) (hd_pow : p ∣ 2 ^ d + 1) :
    1 ≤ d ∧ Odd (a / d) ∧ 3 ≤ a / d ∧ 3 * d ≤ a ∧ d.factorization 2 = a.factorization 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd_pos : 1 ≤ d := odd_prime_dvd_pow_two_add_one_pos hp hp2 hd_pow
  have hd0 : d ≠ 0 := by omega
  have hcast_d : ((2 ^ d + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd_pow
  push_cast at hcast_d
  have hpow_d : (2 : ZMod p) ^ d = -1 := eq_neg_of_add_eq_zero_left hcast_d
  have hcast_a : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha_dvd
  push_cast at hcast_a
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast_a
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd)
  have hq_not_even : ¬ 2 ∣ a / d := by
    rintro ⟨k, hk⟩
    have ha_eq : a = d * (2 * k) := by
      calc a = d * (a / d) := (Nat.mul_div_cancel' hd_dvd).symm
        _ = d * (2 * k) := by rw [hk]
    have h1 : (2 : ZMod p) ^ a = 1 := by
      rw [ha_eq, pow_mul, hpow_d, pow_mul]
      norm_num
    exact hneg_ne (hpow_a.symm.trans h1)
  have hq_odd : Odd (a / d) := Nat.not_even_iff_odd.mp fun he => hq_not_even (even_iff_two_dvd.mp he)
  have hq_ne0 : a / d ≠ 0 := by
    intro h0
    have : a = 0 := by
      calc a = d * (a / d) := (Nat.mul_div_cancel' hd_dvd).symm
        _ = d * 0 := by rw [h0]
        _ = 0 := mul_zero d
    omega
  have hq_ne1 : a / d ≠ 1 := by
    intro h1
    have : a = d := by
      calc a = d * (a / d) := (Nat.mul_div_cancel' hd_dvd).symm
        _ = d * 1 := by rw [h1]
        _ = d := mul_one d
    omega
  have hq_ge3 : 3 ≤ a / d := by
    rcases hq_odd with ⟨k, hk⟩
    omega
  have h3d : 3 * d ≤ a := by
    calc 3 * d = d * 3 := mul_comm 3 d
      _ ≤ d * (a / d) := Nat.mul_le_mul_left d hq_ge3
      _ = a := Nat.mul_div_cancel' hd_dvd
  have hfac : d.factorization 2 = a.factorization 2 := by
    have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' hd_dvd).symm
    conv_rhs => rw [ha_eq]
    rw [Nat.factorization_mul hd0 hq_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_not_even, add_zero]
  exact ⟨hd_pos, hq_odd, hq_ge3, h3d, hfac⟩

/-- Small-exponent case `v2(n) <= 14`: at most one imprimitive repeated odd prime can divide `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → a ≤ 14 →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
      2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
      ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1)).card ≤ 1

/-- Large-exponent even-multiplicity branch: `15 <= v2(n)` and `Even (n.factorization p)`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 15 ≤ a →
    (R.filter (fun p => Even (n.factorization p) ∧ p ∣ 2 ^ a + 1 ∧
      orderOf (2 : ZMod p) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
      ∃ d ∈ Finset.Icc 1 (a / 3), d ∣ a ∧ Odd (a / d) ∧
        d.factorization 2 = a.factorization 2 ∧ p ∣ 2 ^ d + 1)).card ≤ K2

/-- Large-exponent odd-multiplicity branch: `15 <= v2(n)` and `Odd (n.factorization p)`. -/
def H3 : Prop :=
  ∃ K3 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 15 ≤ a →
    (R.filter (fun p => Odd (n.factorization p) ∧ p ∣ 2 ^ a + 1 ∧
      orderOf (2 : ZMod p) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
      ∃ d ∈ Finset.Icc 1 (a / 3), d ∣ a ∧ Odd (a / d) ∧
        d.factorization 2 = a.factorization 2 ∧ p ∣ 2 ^ d + 1)).card ≤ K3

/-- Combines the small-exponent bound with the even and odd multiplicity branches. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro h1 ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨max 1 (K2 + K3), fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  by_cases ha : a ≤ 14
  · exact (h1 n hn hS4 ha).trans (le_max_left 1 (K2 + K3))
  · have ha15 : 15 ≤ a := by omega
    set D := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) < 2 * a ∧
      2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ ∃ d ∈ Finset.range a, d ∣ a ∧ p ∣ 2 ^ d + 1)
    set Deven := R.filter (fun p => Even (n.factorization p) ∧ p ∣ 2 ^ a + 1 ∧
      orderOf (2 : ZMod p) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
      ∃ d ∈ Finset.Icc 1 (a / 3), d ∣ a ∧ Odd (a / d) ∧
        d.factorization 2 = a.factorization 2 ∧ p ∣ 2 ^ d + 1)
    set Dodd := R.filter (fun p => Odd (n.factorization p) ∧ p ∣ 2 ^ a + 1 ∧
      orderOf (2 : ZMod p) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧
      ∃ d ∈ Finset.Icc 1 (a / 3), d ∣ a ∧ Odd (a / d) ∧
        d.factorization 2 = a.factorization 2 ∧ p ∣ 2 ^ d + 1)
    have hsub : D ⊆ Deven ∪ Dodd := by
      intro p hp
      obtain ⟨hpR, hpa, hord, h2k, d, hd_mem, hd_dvd, hpd⟩ := Finset.mem_filter.mp hp
      have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
      have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hd_lt : d < a := Finset.mem_range.mp hd_mem
      obtain ⟨hd1, hq_odd, _, h3d, hfac⟩ :=
        imprimitive_divisor_props hpp hp2 hpa hd_lt hd_dvd hpd
      have hd_icc : d ∈ Finset.Icc 1 (a / 3) :=
        Finset.mem_Icc.mpr ⟨hd1, (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
      have hwit : ∃ d ∈ Finset.Icc 1 (a / 3), d ∣ a ∧ Odd (a / d) ∧
          d.factorization 2 = a.factorization 2 ∧ p ∣ 2 ^ d + 1 :=
        ⟨d, hd_icc, hd_dvd, hq_odd, hfac, hpd⟩
      rcases Nat.even_or_odd (n.factorization p) with he | ho
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, he, hpa, hord, h2k, hwit⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, ho, hpa, hord, h2k, hwit⟩)
    calc D.card
        ≤ (Deven ∪ Dodd).card := Finset.card_le_card hsub
      _ ≤ Deven.card + Dodd.card := Finset.card_union_le Deven Dodd
      _ ≤ K2 + K3 := add_le_add (hK2 n hn hS4 ha15) (hK3 n hn hS4 ha15)
      _ ≤ max 1 (K2 + K3) := le_max_right 1 (K2 + K3)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3
