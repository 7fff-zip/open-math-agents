import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.PowModTotient

/-! Split the depth bound for contributing prime powers into exponent and Fermat-quotient bounds. -/

-- uses note #267912

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2

-- Bound the contribution of the component exponent.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → q ∈ n.primeFactors → q ≠ p →
      p ∣ 1 + q ^ n.factorization q → padicValNat p (n.factorization q) ≤ A

-- Bound the base contribution, which depends only on the two primes.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p q : ℕ, p.Prime → p ≠ 2 → q ∈ n.primeFactors → q ≠ p →
      p ∣ 1 + q ^ n.factorization q → padicValNat p (q ^ (p - 1) - 1) ≤ B

theorem valuation_eq {p q e : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (hq : 1 < q) (he : e ≠ 0) (hc : q.Coprime p) (hplus : p ∣ 1 + q ^ e) :
    padicValNat p (1 + q ^ e) = padicValNat p (q ^ (p - 1) - 1) + padicValNat p e := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hpodd
  have hp2 : ¬ p ∣ 2 := fun h =>
    (Nat.dvd_prime Nat.prime_two).mp h |>.elim hp.ne_one hpodd
  have hp₁ : 0 < p - 1 := by have := hp.one_lt; omega
  have hx : 1 < q ^ e := one_lt_pow₀ hq he
  have hbase : 1 < q ^ (p - 1) := one_lt_pow₀ hq hp₁.ne'
  have hqn := hp.coprime_iff_not_dvd.mp hc.symm
  have hpn : ¬ p ∣ p - 1 :=
    Nat.not_dvd_of_pos_of_lt hp₁ (by have := hp.pos; omega)
  have hminus : ¬ p ∣ q ^ e - 1 := by
    intro h
    have htwo := Nat.dvd_sub hplus h
    have heq : 1 + q ^ e - (q ^ e - 1) = 2 := by omega
    exact hp2 (heq ▸ htwo)
  have hsquare : (q ^ e) ^ 2 - 1 = (1 + q ^ e) * (q ^ e - 1) := by
    simpa [add_comm] using Nat.pow_two_sub_pow_two (q ^ e) 1
  have hleft := padicValNat.pow_sub_pow (p := p) (n := p - 1) hodd
    (show 1 < (q ^ e) ^ 2 from one_lt_pow₀ hx (by decide))
    (show p ∣ (q ^ e) ^ 2 - 1 by rw [hsquare]; exact dvd_mul_of_dvd_left hplus _)
    (fun h => hqn (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))) hp₁.ne'
  rw [one_pow, hsquare, padicValNat.mul (by positivity) (Nat.sub_ne_zero_of_lt hx),
    padicValNat.eq_zero_of_not_dvd hminus, padicValNat.eq_zero_of_not_dvd hpn,
    add_zero, add_zero] at hleft
  have hfermat : p ∣ q ^ (p - 1) - 1 := by
    simpa only [Nat.totient_prime hp] using (Nat.ModEq.pow_totient hc).symm.dvd'
  have hright := padicValNat.pow_sub_pow (p := p) (n := 2 * e) hodd hbase hfermat
    (fun h => hqn (hp.dvd_of_dvd_pow h)) (by positivity)
  rw [one_pow, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) he,
    padicValNat.eq_zero_of_not_dvd hp2, zero_add] at hright
  have heq : ((q ^ e) ^ 2) ^ (p - 1) = (q ^ (p - 1)) ^ (2 * e) := by
    simp only [← pow_mul]
    congr 1
    ac_rfl
  rw [heq] at hleft
  exact hleft.symm.trans hright

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn hcard p hp hpodd q hq hqp _ _ _ hdvd => ?_⟩
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hc : q.Coprime p := hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.dvd_prime hqprime).mp h |>.elim hp.ne_one (Ne.symm hqp)) |>.symm
  have hmodulus : 1 < p ^ (A + B + 1) := one_lt_pow₀ hp.one_lt (by omega)
  have hcp : q.Coprime (p ^ (A + B + 1)) := hc.pow_right _
  have hmod := Nat.ModEq.add_left 1 (Nat.pow_totient_mod (k := n.factorization q) hmodulus hcp)
  have hfull := Nat.modEq_zero_iff_dvd.mp (hmod.trans hdvd.modEq_zero_nat)
  have hplus : p ∣ 1 + q ^ n.factorization q :=
    (dvd_pow_self p (by omega : A + B + 1 ≠ 0)).trans hfull
  have he : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
  have hvaluation := valuation_eq hp hpodd hqprime.one_lt he hc hplus
  have hlow := (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (by positivity)).mp hfull
  have hupperA := hA n hn hcard p q hp hpodd hq hqp hplus
  have hupperB := hB n hn hcard p q hp hpodd hq hqp hplus
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R2
