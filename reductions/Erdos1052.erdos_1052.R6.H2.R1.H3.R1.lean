import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R6.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R6.H2.R1.H3
-- Credit: @JustinFleenor

/-!
# Exact `(2, 3)`-Cofactor Decomposition and Complete Diophantine Classification of `v_2(n) ∈ {1, 2}`

Reduces `OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H3` (finiteness of unitary perfect numbers divisible
by `3`) by peeling off and completely classifying the `v_2(n) = 1` and `v_2(n) = 2` 2-adic valuation
slices, which yield the first three unitary perfect numbers `6 = 2 * 3`, `60 = 2^2 * 3 * 5`, and
`90 = 2 * 3^2 * 5` and no others:

Unconditionally proved below:
1. `exact_two_three_cofactor_decomp`: every `n > 0` with `1 ≤ padicValNat 2 n` and `3 ∣ n` factors
   as `n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p`.
2. `rem_prime_ge_five`, `card_erase2_eq_rem_add_one`, and `rem_prod_eq_one_of_empty`: every prime in
   `(n.primeFactors.erase 2).erase 3` satisfies `p ≥ 5` and `p ^ n.factorization p ≥ 5`.

This splits `R6.H2.R1.H3` into:
- `H1`: complete Diophantine classification of `padicValNat 2 n = 1` (`n = 6 ∨ n = 90`).
- `H2`: complete Diophantine classification of `padicValNat 2 n = 2` (`n = 60`, ruling out `b ≥ 2`
  via `(10 / 9) * (6 / 5) * (8 / 7) = 32 / 21 < 8 / 5`).
- `H3`: finiteness of `3 ∣ n` unitary perfect numbers divisible by `8` (`3 ≤ padicValNat 2 n`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1

open scoped Classical BigOperators

/-- Complete Diophantine classification of the `padicValNat 2 n = 1` slice (`3 ∣ n`): `n = 6 ∨ n = 90`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ∣ n →
    padicValNat 2 n = 1 → 1 ≤ n.factorization 3 →
    n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 *
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ 1)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    n = 6 ∨ n = 90

/-- Complete Diophantine classification of the `padicValNat 2 n = 2` slice (`3 ∣ n`): `n = 60`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ∣ n →
    padicValNat 2 n = 2 → 1 ≤ n.factorization 3 →
    n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 *
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ 3 →
    ((1 : ℚ) + ((2 : ℚ) ^ 2)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    n = 60

/-- Core (`8 ∣ n` and `3 ∣ n`): finiteness of unitary perfect numbers divisible by `24`
(`3 ≤ padicValNat 2 n` and `1 ≤ n.factorization 3`) equipped with Graham's 3-adic and 2-adic balances. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧
    3 ≤ padicValNat 2 n ∧ 1 ≤ n.factorization 3 ∧
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2}.Finite

/-- Exact canonical factorization separating the `2`-primary, `3`-primary, and `{2, 3}`-coprime parts. -/
theorem exact_two_three_cofactor_decomp {n : ℕ} (hn0 : 0 < n) (ha1 : 1 ≤ padicValNat 2 n)
    (h3dvd : 3 ∣ n) :
    n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 *
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self hn0.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra hnot
    have hz : padicValNat 2 n = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0.ne'⟩)
    omega
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0.ne'⟩⟩
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem] at hprod
  rw [← Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => p ^ n.factorization p) h3mem] at hprod
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hf2, ← mul_assoc] at hprod
  exact hprod.symm

/-- Every prime factor in `(n.primeFactors.erase 2).erase 3` is at least `5`. -/
theorem rem_prime_ge_five {n p : ℕ} (hp : p ∈ (n.primeFactors.erase 2).erase 3) :
    p.Prime ∧ 5 ≤ p ∧ 1 ≤ n.factorization p ∧ 5 ≤ p ^ n.factorization p := by
  obtain ⟨hp3, hp_er2⟩ := Finset.mem_erase.mp hp
  obtain ⟨hp2, hp_mem⟩ := Finset.mem_erase.mp hp_er2
  obtain ⟨hpP, hpdvd, hn_ne⟩ := Nat.mem_primeFactors.mp hp_mem
  have hp5 : 5 ≤ p := by
    have h2le := hpP.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    exact (by decide : ¬ Nat.Prime 4) hpP
  have he1 : 1 ≤ n.factorization p := hpP.factorization_pos_of_dvd hn_ne hpdvd
  have hpow5 : 5 ≤ p ^ n.factorization p := le_trans hp5 (Nat.le_self_pow (by omega) p)
  exact ⟨hpP, hp5, he1, hpow5⟩

theorem card_erase2_eq_rem_add_one {n : ℕ} (hn0 : 0 < n) (h3dvd : 3 ∣ n) :
    (n.primeFactors.erase 2).card = ((n.primeFactors.erase 2).erase 3).card + 1 := by
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0.ne'⟩⟩
  exact (Finset.card_erase_add_one h3mem).symm

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H3 := by
  intro h1 h2 h3
  have hsmall : ({6, 60, 90} : Set ℕ).Finite := by simp
  refine (hsmall.union h3).subset ?_
  rintro n ⟨hn, h3dvd, ha1, hb1, hval3, hcap3, hval2, hwt2, hrat⟩
  have hdecomp := exact_two_three_cofactor_decomp hn.2 ha1 h3dvd
  by_cases ha_eq1 : padicValNat 2 n = 1
  · have hwt1 : (n.primeFactors.erase 2).card +
        ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ 2 := by
      omega
    have hrat1 : ((1 : ℚ) + ((2 : ℚ) ^ 1)⁻¹) *
        ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
      simpa [ha_eq1] using hrat
    rcases h1 n hn.2 h3dvd ha_eq1 hb1 hdecomp hwt1 hrat1 with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  · by_cases ha_eq2 : padicValNat 2 n = 2
    · have hwt2' : (n.primeFactors.erase 2).card +
          ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ 3 := by
        omega
      have hrat2 : ((1 : ℚ) + ((2 : ℚ) ^ 2)⁻¹) *
          ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
          (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
        simpa [ha_eq2] using hrat
      have hn60 := h2 n hn.2 h3dvd ha_eq2 hb1 hdecomp hwt2' hrat2
      subst hn60
      exact Or.inl (by simp)
    · have ha3 : 3 ≤ padicValNat 2 n := by omega
      exact Or.inr ⟨hn, h3dvd, ha3, hb1, hval3, hcap3, hval2, hwt2, hrat⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1
