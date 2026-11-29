import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4
import Mathlib

/-!
# Erdős 1052, step `R1.H2.R1.H2.R2.H2.R4.H2`: the prime `3` has a unique simple source

In this branch `n` is unitary perfect (the unitary factors `1 + r ^ e` over `r ^ e ∥ n`
multiply to `2 n`), `4 ∣ a` for `a = v_2(n)`, `3 ∣ n`, every prime of `S` (the odd primes whose
square divides `n`) is at least `128`, and every `z ∈ S` with `z % 3 = 2` has even exponent.

* `H1` (a lemma, proved below as `h1_holds`): read the balance equation modulo `3`. Since
  `3 ∣ 2 n`, the prime `3` divides some unitary factor `1 + p ^ e`. It is not `1 + 2 ^ a`
  (as `4 ∣ a`, `2 ^ a ≡ 1`), not `1 + 3 ^ e`, and not one with `p % 3 = 1` or with
  `p % 3 = 2` and `e` even (each is `2` modulo `3`). So `p % 3 = 2` and `e` is odd; then
  `p ∉ S`, so `p` is a simple prime of `n`. As `3 ∉ S`, `3` divides `n` exactly once, so no
  other unitary factor is divisible by `3`.
* `H2` (the remaining core): the bound on the odd part `n / 2 ^ a` with this unique simple
  `3`-source `p ≡ 2 (mod 3)` as an extra premise.

The glue reads the evenness of the exponents from the step's premise on admissible sets
`N ⊇ S`, applied to `N = S`.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2

/-- The prime `3` of `n` is supplied by exactly one unitary factor, `1 + p` for a simple
prime `p ≡ 2 (mod 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → (∀ z ∈ S, 128 ≤ z) →
    4 ∣ padicValNat 2 n → 3 ∣ n → (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    ∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ p % 3 = 2 ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 3 ∣ 1 + r ^ n.factorization r

/-- The odd-part bound with the unique simple `3`-source as an extra premise. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ p % 3 = 2 ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 3 ∣ 1 + r ^ n.factorization r) →
    n / 2 ^ padicValNat 2 n ≤ M

/-- The unique simple `3`-source, proved. -/
theorem h1_holds : H1 := by
  intro n hn S hS hbig h4 h3 heven
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h3d : 3 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right h3 2
  obtain ⟨p, hp, hp3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3d
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hepos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have hp0 : (1 + p ^ n.factorization p) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp3
  -- the source is not the prime `2`
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := h4
    rw [Nat.factorization_def n Nat.prime_two, hk, pow_mul] at hp0
    have : (2 ^ 4) ^ k % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  -- residues modulo `3`
  have hpow : ∀ e : ℕ, Even e → (p % 3 = 1 ∨ p % 3 = 2) → p ^ e % 3 = 1 := by
    rintro e ⟨k, rfl⟩ hr
    rw [← two_mul, pow_mul, Nat.pow_mod]
    have : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hr with h | h <;> rw [h]
    rw [this, one_pow]
    norm_num
  have hres : p % 3 = 2 ∧ Odd (n.factorization p) := by
    have hp3' : p % 3 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h)
      subst this
      have h33 : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 hepos.ne'
      have : (3 ^ n.factorization 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd h33
      omega
    rcases Nat.even_or_odd (n.factorization p) with he | ho
    · have := hpow _ he (by omega)
      omega
    · refine ⟨?_, ho⟩
      by_contra h1
      have hp1 : p % 3 = 1 := by omega
      have : p ^ n.factorization p % 3 = 1 := by
        rw [Nat.pow_mod, hp1, one_pow]
        norm_num
      omega
  have hpS : p ∉ S := fun h =>
    (Nat.not_even_iff_odd.mpr hres.2) (heven p h hres.1)
  have hp1 : n.factorization p = 1 := by
    by_contra hne
    exact hpS ((hS p).mpr ⟨hpp, hp2,
      (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  refine ⟨p, hp, hpS, hp1, hres.1, fun r hr hr3 => ?_⟩
  -- a second source would put `9` into `2 n`, so `3 ∈ S`
  have hrp : r ≠ p := Finset.ne_of_mem_erase hr
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hr))
  have h9 : 3 ^ 2 ∣ 2 * n := by
    rw [← hprod]
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _
      (fun q => 1 + q ^ n.factorization q) hsub)
    rw [Finset.prod_pair (Ne.symm hrp), pow_two]
    exact mul_dvd_mul hp3 hr3
  have hcop : Nat.Coprime (3 ^ 2) 2 := by norm_num
  have h9n : 3 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h9
  have := hbig 3 ((hS 3).mpr ⟨Nat.prime_three, by norm_num, h9n⟩)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4.H2 := by
  intro h1 h2
  obtain ⟨M, hM⟩ := h2
  refine ⟨M, fun n hn hsq S hS hadm hprod h4 h3 hN =>
    hM n hn hsq S hS hadm hprod h4 h3 hN
      (h1 n hn S hS (fun z hz => (hadm z hz).1) h4 h3 (fun z hz hz3 => ?_))⟩
  exact (hN S (subset_refl S)
    (fun w hw => ⟨((hS w).mp hw).1, (hadm w hw).1, (hadm w hw).2⟩) hprod).2 z hz hz3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2
