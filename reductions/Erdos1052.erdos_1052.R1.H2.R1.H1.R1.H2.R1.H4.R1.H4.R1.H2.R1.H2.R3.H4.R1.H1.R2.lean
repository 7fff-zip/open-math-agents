import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import Mathlib

-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (fac_one mem_pf odd_dvd pair_dvd single_dvd thirteen_dvd)

private lemma prime_mem_of_dvd_double {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 * n) : q ∈ n.primeFactors := by
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact mem_pf hn hq (odd_dvd hcop hd)

private lemma root_mem {n d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % (2 * d) = d) (hq : q.Prime) (hq2 : q ≠ 2)
    (hroot : q ∣ 53 ^ d + 1) : q ∈ n.primeFactors := by
  let e := n.factorization 53
  have heq : e = d * (2 * (e / (2 * d)) + 1) := calc
    e = e % (2 * d) + (2 * d) * (e / (2 * d)) := (Nat.mod_add_div _ _).symm
    _ = d * (2 * (e / (2 * d)) + 1) := by rw [he]; ring
  have hodd : Odd (2 * (e / (2 * d)) + 1) := ⟨e / (2 * d), rfl⟩
  have hlift := Odd.nat_add_dvd_pow_add_pow (53 ^ d) 1 hodd
  rw [one_pow, ← pow_mul, ← heq, Nat.add_comm (53 ^ e) 1] at hlift
  have hz : 53 ∈ n.primeFactors :=
    mem_pf h.2.ne' (by norm_num) (dvd_trans (by decide : 53 ∣ 53 ^ 2) ((hS 53).mpr rfl).2.2)
  exact prime_mem_of_dvd_double h.2.ne' hq hq2 (hroot.trans (hlift.trans (single_dvd h hz)))

private lemma child_mem {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp53 : p ≠ 53)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + p) : q ∈ n.primeFactors := by
  have hs := single_dvd h hp
  rw [fac_one h.2.ne' hS hp hp2 hp53, pow_one] at hs
  exact prime_mem_of_dvd_double h.2.ne' hq hq2 (hd.trans hs)

private lemma no_seven_square {n : ℕ} (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) :
    ¬ 7 ^ 2 ∣ n := fun h => (by decide : (7 : ℕ) ≠ 53) ((hS 7).mp ⟨by norm_num, by decide, h⟩)

private lemma no_thirteen_square {n : ℕ}
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) :
    ¬ 13 ^ 2 ∣ n := fun h => (by decide : (13 : ℕ) ≠ 53) ((hS 13).mp ⟨by norm_num, by decide, h⟩)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma restricted_valuation {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : 4096 ∣ n.factorization 53) (ha4 : padicValNat 2 n % 4 = 2)
    (ha3 : 3 ∣ padicValNat 2 n) (h13 : 13 ∣ n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4) :
    n.factorization 53 % 8192 = 4096 ∨ 262144 ∣ n.factorization 53 := by
  let e := n.factorization 53
  change e % 8192 = 4096 ∨ 262144 ∣ e
  by_cases h12 : e % 8192 = 4096
  · exact Or.inl h12
  right
  have h8192 : 8192 ∣ e := by omega
  -- The forced prime and 13 would both supply a factor of 7.
  have h13' : e % 16384 ≠ 8192 := by
    intro hlevel
    have hq := root_mem (d := 8192) h hS hlevel (by norm_num : Nat.Prime 497221633)
      (by decide) (by decide +kernel)
    have h13pf := mem_pf h.2.ne' (by norm_num : Nat.Prime 13) h13
    have hpair := pair_dvd h hq h13pf (by decide)
    rw [fac_one h.2.ne' hS hq (by decide) (by decide),
      fac_one h.2.ne' hS h13pf (by decide) (by decide), pow_one, pow_one] at hpair
    exact no_seven_square hS (odd_dvd (by decide)
      ((by decide : 7 ^ 2 ∣ (1 + 497221633) * (1 + 13)).trans hpair))
  have h16384 : 16384 ∣ e := by omega
  have h14 : e % 32768 ≠ 16384 := by
    intro hlevel
    have hq := root_mem (d := 16384) h hS hlevel (by norm_num : Nat.Prime 65537)
      (by decide) (by decide +kernel)
    exact (by decide : 65537 % 3 ≠ 1) (hres 65537 hq (by decide) (by decide) (by decide) (by decide)).1
  have h32768 : 32768 ∣ e := by omega
  -- The forced prime chain ends at a second supplier of 13.
  have h15 : e % 65536 ≠ 32768 := by
    intro hlevel
    have hq := root_mem (d := 32768) h hS hlevel (by norm_num : Nat.Prime 2752513)
      (by decide) (by decide +kernel)
    have hc := child_mem h hS hq (by decide) (by decide) (by norm_num : Nat.Prime 1376257)
      (by decide) (by decide)
    have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2pf : 2 ∈ n.primeFactors :=
      mem_pf h.2.ne' Nat.prime_two ((Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega))
    have hpair := pair_dvd h h2pf hc (by decide)
    rw [ha, fac_one h.2.ne' hS hc (by decide) (by decide), pow_one] at hpair
    have h13sq : 13 ^ 2 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + 1376257) := by
      rw [pow_two]
      exact Nat.mul_dvd_mul (thirteen_dvd (by omega)) (by decide)
    exact no_thirteen_square hS (odd_dvd (by decide) (h13sq.trans hpair))
  have h65536 : 65536 ∣ e := by omega
  have h16 : e % 131072 ≠ 65536 := by
    intro hlevel
    have hq := root_mem (d := 65536) h hS hlevel (by norm_num : Nat.Prime 983826433)
      (by decide) (by decide +kernel)
    have hc := child_mem h hS hq (by decide) (by decide) (by norm_num : Nat.Prime 173)
      (by decide) (by decide)
    exact (by decide : 173 % 3 ≠ 1) (hres 173 hc (by decide) (by decide) (by decide) (by decide)).1
  have h131072 : 131072 ∣ e := by omega
  have h17 : e % 262144 ≠ 131072 := by
    intro hlevel
    have hq := root_mem (d := 131072) h hS hlevel (by norm_num : Nat.Prime 786433)
      (by decide) (by decide +kernel)
    have hc := child_mem h hS hq (by decide) (by decide) (by norm_num : Nat.Prime 11)
      (by decide) (by decide)
    exact (by decide : 11 % 3 ≠ 1) (hres 11 hc (by decide) (by decide) (by decide) (by decide)).1
  omega

/-- Bound the binary exponent when the exponent of 53 has 2-adic valuation 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199,
      223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347,
      349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    n.factorization 53 % 8192 = 4096 →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when the 53-adic exponent is divisible by 2^18. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → 3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199,
      223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347,
      349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    262144 ∣ n.factorization 53 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1.H1 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, fun n h hS he h20 h28 h4 h3 h5 hres hsieve ha3 h7 h13 => ?_⟩
  rcases restricted_valuation h hS he h4 ha3 h13 hres with hl | hh
  · exact (h₁ n h hS he h20 h28 h4 h3 h5 hres hsieve ha3 h7 h13 hl).trans (le_max_left _ _)
  · exact (h₂ n h hS he h20 h28 h4 h3 h5 hres hsieve ha3 h7 h13 hh).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2
