import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

/-!
When the unitary-divisor product uses exactly one factor of five, and the
two-adic exponent is two modulo four, that factor of five comes from the
power of two. The exponent cannot be divisible by five, and the other
prime-power components cannot supply another factor of five.
-/

open Finset
open scoped BigOperators

namespace LeftToSolve1052

private theorem five_dvd_seed {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have hperiod : (2 : ℕ) ^ 4 ≡ 1 [MOD 5] := by decide
  have hexp : a = 4 * (a / 4) + 2 := by omega
  have hpower : (2 : ℕ) ^ a ≡ 4 [MOD 5] := by
    conv_lhs => rw [hexp, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using
      (hperiod.pow (a / 4)).mul (show (2 : ℕ) ^ 2 ≡ 4 [MOD 5] by decide)
  exact Nat.modEq_zero_iff_dvd.mp ((hpower.add_left 1).trans (by decide))

private theorem twenty_five_dvd_seed {a : ℕ} (ha : a % 4 = 2) (hd : 5 ∣ a) :
    25 ∣ 1 + 2 ^ a := by
  obtain ⟨k, hk⟩ := hd
  have hk4 : k % 4 = 2 := by
    rw [hk, Nat.mul_mod] at ha
    simpa using ha
  have hexp : a = 20 * (k / 4) + 10 := by
    rw [hk]
    omega
  have hperiod : (2 : ℕ) ^ 20 ≡ 1 [MOD 25] := by decide
  have hpower : (2 : ℕ) ^ a ≡ 24 [MOD 25] := by
    rw [hexp, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using
      (hperiod.pow (k / 4)).mul (show (2 : ℕ) ^ 10 ≡ 24 [MOD 25] by decide)
  exact Nat.modEq_zero_iff_dvd.mp ((hpower.add_left 1).trans (by decide))

theorem five_valuation_one {n : ℕ} (hn : n ≠ 0)
    (ha : n.factorization 2 % 4 = 2) (hfive : n.factorization 5 = 1)
    (hprod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    (¬ 5 ∣ n.factorization 2) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 5 ∣ 1 + p ^ n.factorization p) ∧
      3 ∣ n := by
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  change (∏ p ∈ n.primeFactors, f p) = 2 * n at hprod
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have hfive_mem : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have hval : (2 * n).factorization 5 = 1 := by
    rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, hfive,
      Nat.factorization_eq_zero_of_lt (by decide : 2 < 5), zero_add]
  have hnot25 : ¬ 25 ∣ 2 * n := by
    intro hd
    have hp : Nat.Prime 5 := by decide
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn)).mp
      (show 5 ^ 2 ∣ 2 * n from hd)
    omega
  have hseed_dvd : f 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem f htwo
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    exact hnot25 ((twenty_five_dvd_seed ha hd).trans hseed_dvd)
  · intro p hp hp2 hdiv
    have hp_erase : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hp⟩
    have hboth : f 2 * f p ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ f htwo]
      exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem f hp_erase)
    exact hnot25 (((mul_dvd_mul (five_dvd_seed ha) hdiv) : 5 * 5 ∣ f 2 * f p).trans hboth)
  · have h3 : 3 ∣ f 5 := by
      dsimp [f]
      rw [hfive]
      decide
    have hbig : f 5 ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem f hfive_mem
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp (h3.trans hbig)).resolve_left (by decide)

end LeftToSolve1052

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R1

private theorem two_valuation_balance {n : ℕ} (hn : n ≠ 0) (ha : 0 < n.factorization 2)
    (hprod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  change (∏ p ∈ n.primeFactors, f p) = 2 * n at hprod
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos ha.ne', hn⟩
  have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha.ne'
  have hseed : (f 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    change 2 ∣ 1 + 2 ^ n.factorization 2 at h
    have he := Nat.dvd_iff_mod_eq_zero.mp hpow
    have ho := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have hnonzero : ∀ p ∈ n.primeFactors.erase 2, f p ≠ 0 := by
    intro p _
    dsimp [f]
    omega
  have hval := congrArg (fun m : ℕ => m.factorization 2) hprod
  change (∏ p ∈ n.primeFactors, f p).factorization 2 = (2 * n).factorization 2 at hval
  rw [← Finset.mul_prod_erase _ f htwo,
    Nat.factorization_mul (by dsimp [f]; omega) (Finset.prod_ne_zero_iff.mpr hnonzero),
    Finsupp.add_apply, hseed, zero_add, Nat.factorization_prod_apply hnonzero,
    Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hval
  exact hval.trans (Nat.add_comm 1 _)

/-- A bound on the number of odd prime-power components after the proved sieve. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 4 = 2 → n.factorization 5 = 1 →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5,
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5,
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 5 ∣ 1 + p ^ n.factorization p) →
    3 ∣ n → (n.primeFactors.erase 2).card ≤ K

/-- A bound on the number of powers of two supplied by any one odd component. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 4 = 2 → n.factorization 5 = 1 →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5,
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5,
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 5 ∣ 1 + p ^ n.factorization p) →
    3 ∣ n → ∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤ L

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1.H4 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h1
  obtain ⟨L, hL⟩ := h2
  refine ⟨K * L, ?_⟩
  intro n hn ha hfive hr hres hrat hseed hcard hodd
  have hnat := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have ha_eq := Nat.factorization_def n Nat.prime_two
  have ha_mod : n.factorization 2 % 4 = 2 := by simpa only [ha_eq] using ha
  obtain ⟨ha5, hno5, hthree⟩ :=
    LeftToSolve1052.five_valuation_one hn.2.ne' ha_mod hfive hnat
  have ha5' : ¬ 5 ∣ padicValNat 2 n := by simpa only [ha_eq] using ha5
  have hcount := hK n hn ha hfive hr hres hrat hseed hcard hodd ha5' hno5 hthree
  have hweighted := hL n hn ha hfive hr hres hrat hseed hcard hodd ha5' hno5 hthree
  have hval := two_valuation_balance hn.2.ne' (by omega : 0 < n.factorization 2) hnat
  have hsum : (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) ≤
      (n.primeFactors.erase 2).card * L := by
    calc
      _ ≤ ∑ _p ∈ n.primeFactors.erase 2, L := Finset.sum_le_sum hweighted
      _ = _ := by simp
  have hbound := hsum.trans (Nat.mul_le_mul_right L hcount)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R1
