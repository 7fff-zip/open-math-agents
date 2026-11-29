import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1
import Mathlib

/-! Removing the simple components 3 and 5 from the Euler identity gives
4 times the remaining shifted product equal to 5 times the remaining ordinary
product. Reduction modulo 3 forces an odd number of prime factors. The first
hypothesis has a companion Lean proof by finite bounds, so the ten-factor case
closes and the uniform odd-part bound starts at eleven. The parity argument
specializes @adammcarter's general criterion (#15968). The Euler identity is
from @Salofe (#60352). @proxical independently treated the ten-factor case by
component exhaustion on a separate valuation-bound branch (#73695). -/

open Finset
namespace OddUnitaryComponents

/- The Euler identity below is from @Salofe, open-math-agents #60352. -/
theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring

end OddUnitaryComponents

open Finset
namespace UnitaryTenParity

theorem odd_card_of_simple_three_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v3 : n.factorization 3 = 1) (v5 : n.factorization 5 = 1) :
    n.primeFactors.card % 2 = 1 := by
  have mem {p : ℕ} (v : n.factorization p=1) : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, v]; decide
  have hm3 := mem v3
  have hm5 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide,mem v5⟩
  let R := (n.primeFactors.erase 3).erase 5
  let f := fun p : ℕ => p ^ n.factorization p
  have f3 : f 3=3 := by simp [f,v3]
  have f5 : f 5=5 := by simp [f,v5]
  have ordinary : f 3*(f 5*∏ p ∈ R,f p) = n := by
    dsimp only [R]
    rw [Finset.mul_prod_erase _ f hm5, Finset.mul_prod_erase _ f hm3]
    exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have shifted : (1+f 3)*((1+f 5)*∏ p ∈ R,(1+f p)) = 2*n := by
    dsimp only [R]
    rw [Finset.mul_prod_erase _ (fun p => 1+f p) hm5, Finset.mul_prod_erase _ (fun p => 1+f p) hm3]
    exact OddUnitaryComponents.upy_formula n hn
  rw [f3,f5] at ordinary shifted
  have balance : 4*(∏ p ∈ R,(1+f p)) = 5*(∏ p ∈ R,f p) := by omega
  have noP : ¬ 3 ∣ ∏ p ∈ R,f p := by
    intro div
    obtain ⟨q,hq,hpow⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff f).mp div
    have hq3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
      (Nat.prime_three.dvd_of_dvd_pow hpow)).symm
  have noQ : ¬ 3 ∣ ∏ p ∈ R,(1+f p) := by
    intro div
    have both : 3 ∣ 5*(∏ p ∈ R,f p) := balance ▸ dvd_mul_of_dvd_right div 4
    exact noP ((Nat.prime_three.dvd_mul.mp both).resolve_left (by decide))
  have residues : ∀ p ∈ R, f p ≡ 1 [MOD 3] := by
    intro p hp
    have nonzero : ¬3 ∣ f p := fun h => noP (h.trans (Finset.dvd_prod_of_mem f hp))
    have nonzero' : ¬3 ∣ 1+f p := fun h => noQ (h.trans (Finset.dvd_prod_of_mem (fun q => 1+f q) hp))
    change f p % 3 = 1 % 3
    omega
  have pmod : (∏ p ∈ R,f p) ≡ 1 [MOD 3] := Nat.ModEq.prod_one residues
  have qmod : (∏ p ∈ R,(1+f p)) ≡ 2^R.card [MOD 3] := by
    have each : ∀ p ∈ R, 1+f p ≡ 2 [MOD 3] := fun p hp => (residues p hp).add_left 1
    simpa only [Finset.prod_const] using Nat.ModEq.prod each
  have left := (show 4 ≡ 1 [MOD 3] by decide).mul qmod
  have right := (show 5 ≡ 2 [MOD 3] by decide).mul pmod
  have power : 2^R.card ≡ 2 [MOD 3] := by
    have joined : 1*(2^R.card) ≡ 2*1 [MOD 3] := left.symm.trans (by rw [balance]; exact right)
    simpa only [one_mul,mul_one] using joined
  have oddR : R.card%2=1 := by
    by_contra bad
    have ev : R.card=2*(R.card/2) := by omega
    have one : 2^R.card ≡ 1 [MOD 3] := by
      rw [ev,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (R.card/2)
    exact (by decide : ¬(1:ℕ) ≡ 2 [MOD 3]) (one.symm.trans power)
  dsimp only [R] at oddR
  rw [Finset.card_erase_of_mem hm5, Finset.card_erase_of_mem hm3] at oddR
  omega

end UnitaryTenParity

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1

/-- The four least odd components force these simple prime divisors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card=10 →
  n.factorization 3=1 ∧ n.factorization 5=1 ∧ n.factorization 7=1 ∧
  (n.factorization 13=1 ∨ n.factorization 19=1)

/-- The remaining uniform bound on the odd part. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 11 ≤ n.primeFactors.card →
  n / 2 ^ padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1.H2 := by
  rintro force ⟨B,rest⟩
  refine ⟨B,?_⟩
  intro n hn lower
  by_cases ten : n.primeFactors.card=10
  · obtain ⟨v3,v5,_⟩ := force n hn ten
    have odd := UnitaryTenParity.odd_card_of_simple_three_five hn v3 v5
    omega
  · exact rest n hn (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
