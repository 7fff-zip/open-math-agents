import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H3
-- Credit: @ALavault

/-!
# Valuation-2 vs higher 3-adic budget and binary-ternary quadratic collisions in the single 9-donor branch

In step H3 of R3, `n` is unitary perfect with `3 ∈ S`, `2 ≤ S.card`, `a = padicValNat 2 n` even,
and at least one odd prime `q` with `q % 3 = 2`, `n.factorization q % 2 = 1`, and
`q % 9 = 8 ∨ 3 ∣ n.factorization q` (so `9 ∣ 1 + q ^ n.factorization q`).

Orthogonally to R1 (which drops `S`, `e(3)` and `a` mod 4), we split on `n.factorization 3 = 2`
(with `a % 4 = 2` vs `a % 4 = 0`) versus `3 ≤ n.factorization 3` (`27 ∣ n`), proving unconditionally:
1. Mod-27 obstructions on `1 + b ^ e` (`b % 3 = 2`, `e` odd): any of `b % 27 = 26`, `9 ∣ e`, or
   `b % 9 = 8 ∧ 3 ∣ e` forces `27 ∣ 1 + b ^ e`, hence `27 ∣ n`.
2. When `n.factorization 3 = 2`: `5 ∣ n`; the 9-donor `q` satisfies `q % 27 ≠ 26`,
   `¬ 9 ∣ n.factorization q`, and `¬ (q % 9 = 8 ∧ 3 ∣ n.factorization q)`; every other odd prime
   `p ∣ n` (`p ≠ 2`, `p ≠ q`) with `p % 3 = 2` has even exponent `≥ 2` and therefore lies in `S`
   (in particular every simple odd prime `p ≠ q` is `1` mod `3`, and any `2` mod `3` prime factor
   `c` of `2 ^ a + 1` satisfies `c = q ∨ (c ∈ S ∧ n.factorization c % 2 = 0)`).
3. When `n.factorization 3 = 2` and `a % 4 = 2`: `5 ∈ S`, and if `q = 5` then
   `n.factorization 5 % 6 = 3` and `7 ∣ n` (whereas `q ≠ 5` forces `n.factorization 5 % 2 = 0`).
4. Binary-ternary collisions: whenever `a % 4 = 2` and `n.factorization 3 % 4 = 2`, quadratic
   reciprocity forces `p ^ 2 ∣ n` (`p ∈ S`) for every prime `p ≡ 5 (mod 24)` with
   `p / 4 ∣ a / 2` and `p / 4 ∣ n.factorization 3 / 2` (in particular `5 ∈ S`); and whenever
   `a % 8 = 4` and `n.factorization 3 % 16 = 8`, `17 ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.Erdos1052H1R2
  (nine_dvd_one_add_pow_iff three_dvd_one_add_pow_iff)

lemma twenty_seven_dvd_of_mod27 {b e : ℕ} (ho : e % 2 = 1) (hb : b % 27 = 26) :
    27 ∣ 1 + b ^ e := by
  have hodd : Odd e := Nat.odd_iff.mpr ho
  have h1 : b + 1 ∣ b ^ e + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow b 1
  have h27 : 27 ∣ b + 1 := by omega
  simpa [add_comm] using h27.trans h1

lemma twenty_seven_dvd_of_mod9_three {b e : ℕ} (ho : e % 2 = 1) (hb9 : b % 9 = 8) (h3 : 3 ∣ e) :
    27 ∣ 1 + b ^ e := by
  obtain ⟨k, hk⟩ := h3
  have hok : Odd k := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ho)).2
  have hshift : (b ^ 3) + 1 ∣ (b ^ 3) ^ k + 1 := by
    simpa using hok.nat_add_dvd_pow_add_pow (b ^ 3) 1
  have hmod : (1 + b ^ 3) % 27 = 0 := by
    rw [Nat.add_mod, Nat.pow_mod]
    rcases (by omega : b % 27 = 8 ∨ b % 27 = 17 ∨ b % 27 = 26) with h | h | h <;> rw [h]
  have h27 : 27 ∣ 1 + b ^ 3 := Nat.dvd_of_mod_eq_zero hmod
  rw [hk, pow_mul]
  exact h27.trans (by simpa [add_comm] using hshift)

lemma twenty_seven_dvd_of_nine_dvd {b e : ℕ} (ho : e % 2 = 1) (hb3 : b % 3 = 2) (h9 : 9 ∣ e) :
    27 ∣ 1 + b ^ e := by
  obtain ⟨k, hk⟩ := h9
  have hok : Odd k := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ho)).2
  have hshift : (b ^ 9) + 1 ∣ (b ^ 9) ^ k + 1 := by
    simpa using hok.nat_add_dvd_pow_add_pow (b ^ 9) 1
  have hmod : (1 + b ^ 9) % 27 = 0 := by
    rw [Nat.add_mod, Nat.pow_mod]
    rcases (by omega : b % 27 = 2 ∨ b % 27 = 5 ∨ b % 27 = 8 ∨ b % 27 = 11 ∨
        b % 27 = 14 ∨ b % 27 = 17 ∨ b % 27 = 20 ∨ b % 27 = 23 ∨ b % 27 = 26) with
      h | h | h | h | h | h | h | h | h <;> rw [h]
  have h27 : 27 ∣ 1 + b ^ 9 := Nat.dvd_of_mod_eq_zero hmod
  rw [hk, pow_mul]
  exact h27.trans (by simpa [add_comm] using hshift)

lemma two_pow_half_mod (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 5) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega),
    if_neg (by omega)] at h
  push_cast at h
  exact h.symm

lemma three_pow_half_mod (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h3 : p % 3 = 2) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  have hrec' : legendreSym p 3 = legendreSym 3 p := by
    push_cast at hrec
    exact hrec.symm
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      push_cast
      omega
    rw [hm, legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have h := legendreSym.eq_pow p 3
  rw [hrec', h3p] at h
  push_cast at h
  exact h.symm

lemma sq_dvd_of_mod24_five {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3n : 3 ∣ n)
    (hp : p.Prime) (h24 : p % 24 = 5) (ha : padicValNat 2 n % 4 = 2)
    (he : n.factorization 3 % 4 = 2) (hda : p / 4 ∣ padicValNat 2 n / 2)
    (hde : p / 4 ∣ n.factorization 3 / 2) : p ^ 2 ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hhalf : p / 2 = 2 * (p / 4) := by omega
  have h2 : (2 : ZMod p) ^ padicValNat 2 n = -1 := by
    obtain ⟨α, hα⟩ := hda
    have hodd : Odd α := by
      have h1 : (padicValNat 2 n / 2) % 2 = 1 := by omega
      rw [hα] at h1
      exact (Nat.odd_mul.mp (Nat.odd_iff.mpr h1)).2
    have hae : padicValNat 2 n = (p / 2) * α := by
      have h2a : padicValNat 2 n = 2 * (padicValNat 2 n / 2) := by omega
      rw [h2a, hα, hhalf]
      ring
    rw [hae, pow_mul, two_pow_half_mod p (by omega), hodd.neg_one_pow]
  have h3 : (3 : ZMod p) ^ n.factorization 3 = -1 := by
    obtain ⟨β, hβ⟩ := hde
    have hodd : Odd β := by
      have h1 : (n.factorization 3 / 2) % 2 = 1 := by omega
      rw [hβ] at h1
      exact (Nat.odd_mul.mp (Nat.odd_iff.mpr h1)).2
    have hbe : n.factorization 3 = (p / 2) * β := by
      have h2e : n.factorization 3 = 2 * (n.factorization 3 / 2) := by omega
      rw [h2e, hβ, hhalf]
      ring
    rw [hbe, pow_mul, three_pow_half_mod p (by omega) (by omega), hodd.neg_one_pow]
  have hd2 : p ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2]
    ring
  have hd3 : p ∣ 1 + 3 ^ n.factorization 3 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h3]
    ring
  have hbal := prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hsub : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h2mem
    · rw [Finset.mem_singleton.mp hx]
      exact h3mem
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hbal, fact2_eq n] at hdvd
  have hp2 : p ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hd2 hd3).trans hdvd
  have hcop : Nat.Coprime (p ^ 2) 2 := (cop2 hp (by omega)).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hp2

lemma seventeen_mem_S_of_mod {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∈ S)
    (ha8 : padicValNat 2 n % 8 = 4) (he16 : n.factorization 3 % 16 = 8) : 17 ∈ S := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have h3n : 3 ∣ n := (by decide : 3 ∣ 3 ^ 2).trans ((hS 3).mp h3S).2.2
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hd2 : 17 ∣ 1 + 2 ^ n.factorization 2 := by
    have hm : n.factorization 2 % (2 * 4) = 4 := by rw [fact2_eq n]; exact ha8
    exact (by norm_num : 17 ∣ 1 + 2 ^ 4).trans (one_add_pow_dvd_of_odd_mul hm)
  have hd3 : 17 ∣ 1 + 3 ^ n.factorization 3 :=
    (by norm_num : 17 ∣ 1 + 3 ^ 8).trans (one_add_pow_dvd_of_odd_mul he16)
  have hsub : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h2mem
    · rw [Finset.mem_singleton.mp hx]
      exact h3mem
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), prod_eq_two_mul hn] at hdvd
  have h17sq2 : 17 ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hd2 hd3).trans hdvd
  have h17sq : 17 ^ 2 ∣ n :=
    ((cop2 (by norm_num : Nat.Prime 17) (by decide)).pow_left 2).dvd_of_dvd_mul_left h17sq2
  exact (hS 17).mpr ⟨by norm_num, by decide, h17sq⟩

lemma e3_eq_two_props {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (he3 : n.factorization 3 = 2)
    (hq : q ∈ n.primeFactors) (hq3 : q % 3 = 2)
    (hqo : n.factorization q % 2 = 1) (h8or3 : q % 9 = 8 ∨ 3 ∣ n.factorization q) :
    q % 27 ≠ 26 ∧ ¬ 9 ∣ n.factorization q ∧ ¬ (q % 9 = 8 ∧ 3 ∣ n.factorization q) ∧
    (q = 5 → n.factorization 5 % 6 = 3 ∧ 7 ∣ n ∧ 5 ∈ S) ∧
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ q → p % 3 = 2 → p ∈ S ∧ n.factorization p % 2 = 0) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnot27n : ¬ 27 ∣ n := by
    intro h27
    have hge3 : 3 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp (by simpa using h27)
    omega
  have hnot27q : ¬ 27 ∣ 1 + q ^ n.factorization q := by
    intro h27
    have h272 : 27 ∣ 2 * n := dvd_two_mul_of_src hn hq h27
    exact hnot27n ((by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h272)
  have h9q : 9 ∣ 1 + q ^ n.factorization q :=
    (nine_dvd_one_add_pow_iff hq3).mpr ⟨hqo, h8or3⟩
  have hq27 : q % 27 ≠ 26 := fun h26 => hnot27q (twenty_seven_dvd_of_mod27 hqo h26)
  have hq9e : ¬ 9 ∣ n.factorization q :=
    fun h9e => hnot27q (twenty_seven_dvd_of_nine_dvd hqo hq3 h9e)
  have hqboth : ¬ (q % 9 = 8 ∧ 3 ∣ n.factorization q) :=
    fun ⟨hb9, h3e⟩ => hnot27q (twenty_seven_dvd_of_mod9_three hqo hb9 h3e)
  refine ⟨hq27, hq9e, hqboth, ?_, ?_⟩
  · rintro rfl
    have h3e5 : 3 ∣ n.factorization 5 := h8or3.resolve_left (by decide)
    have hm6 : n.factorization 5 % 6 = 3 := by omega
    obtain ⟨k, hk⟩ := h3e5
    have hok : Odd k := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr hqo)).2
    have hshift : 5 ^ 3 + 1 ∣ (5 ^ 3) ^ k + 1 := by
      have hs := hok.nat_add_dvd_pow_add_pow (5 ^ 3) 1
      rwa [one_pow] at hs
    have h7src : 7 ∣ 1 + 5 ^ n.factorization 5 := by
      rw [hk, pow_mul, add_comm]
      exact (by norm_num : 7 ∣ 5 ^ 3 + 1).trans hshift
    have h7n : 7 ∣ n := dvd_of_dvd_two_mul (cop2 (by norm_num) (by decide))
      (dvd_two_mul_of_src hn hq h7src)
    have h5sq : 5 ^ 2 ∣ n :=
      ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mpr (by omega)
    exact ⟨hm6, h7n, (hS 5).mpr ⟨by norm_num, by decide, h5sq⟩⟩
  · intro p hp hp2 hpq hp3
    have hpeven : n.factorization p % 2 = 0 := by
      by_contra hpodd
      have hpo1 : n.factorization p % 2 = 1 := by omega
      have h3p : 3 ∣ 1 + p ^ n.factorization p :=
        (three_dvd_one_add_pow_iff (Nat.prime_of_mem_primeFactors hp) (fact_pos hp)).mpr ⟨hp3, hpo1⟩
      have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hp
        · rw [Finset.mem_singleton.mp hx]
          exact hq
      have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
      rw [Finset.prod_pair hpq, prod_eq_two_mul hn] at hdvd
      have h272 : 27 ∣ 2 * n := (Nat.mul_dvd_mul h3p h9q).trans hdvd
      exact hnot27n ((by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h272)
    have hge2 : 2 ≤ n.factorization p := by
      have := fact_pos hp
      omega
    have hpsq : p ^ 2 ∣ n :=
      ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn0).mpr hge2
    exact ⟨(hS p).mpr ⟨Nat.prime_of_mem_primeFactors hp, hp2, hpsq⟩, hpeven⟩

/-- Case `n.factorization 3 = 2` and `padicValNat 2 n % 4 = 2` (`5 ∈ S` forced). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 5 ∈ S → n.factorization 3 = 2 → padicValNat 2 n % 4 = 2 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧
      (q % 9 = 8 ∨ 3 ∣ n.factorization q) ∧ q % 27 ≠ 26 ∧ ¬ 9 ∣ n.factorization q ∧
      ¬ (q % 9 = 8 ∧ 3 ∣ n.factorization q) ∧
      (q = 5 → n.factorization 5 % 6 = 3 ∧ 7 ∣ n) ∧
      (q ≠ 5 → n.factorization 5 % 2 = 0) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ q → p % 3 = 2 → p ∈ S ∧ n.factorization p % 2 = 0)) →
    padicValNat 2 n ≤ A

/-- Case `n.factorization 3 = 2` and `4 ∣ padicValNat 2 n` (`5 ∣ n` and Fermat `2 mod 3` witness pinned). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 5 ∣ n → n.factorization 3 = 2 → padicValNat 2 n % 4 = 0 → 4 ≤ padicValNat 2 n →
    (padicValNat 2 n % 8 = 4 → 17 ∣ n) → (padicValNat 2 n % 16 = 8 → 257 ∣ n) →
    (padicValNat 2 n % 32 = 16 → 65537 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧
      (q % 9 = 8 ∨ 3 ∣ n.factorization q) ∧ q % 27 ≠ 26 ∧ ¬ 9 ∣ n.factorization q ∧
      ¬ (q % 9 = 8 ∧ 3 ∣ n.factorization q) ∧
      (q = 5 → n.factorization 5 % 6 = 3 ∧ 7 ∣ n ∧ 5 ∈ S) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ q → p % 3 = 2 → p ∈ S ∧ n.factorization p % 2 = 0) ∧
      (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧
        (c = q ∨ (c ∈ S ∧ n.factorization c % 2 = 0)))) →
    padicValNat 2 n ≤ A

/-- Higher 3-adic valuation branch `3 ≤ n.factorization 3` (`27 ∣ n`) with binary-ternary collisions. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 3 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) → (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    (padicValNat 2 n % 16 = 8 → 257 ∣ n) → (padicValNat 2 n % 32 = 16 → 65537 ∣ n) →
    (padicValNat 2 n % 4 = 2 → n.factorization 3 % 4 = 2 → 5 ∈ S ∧
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 24 = 5 ∧
        p / 4 ∣ padicValNat 2 n / 2 ∧ p / 4 ∣ n.factorization 3 / 2) → T.card + 1 ≤ S.card) →
    (padicValNat 2 n % 8 = 4 → n.factorization 3 % 16 = 8 → 17 ∈ S) →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧
      (q % 9 = 8 ∨ 3 ∣ n.factorization q)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hcard hna h3S hge2 hm4 hm8 hm16 hm6 hm10 hm14 hsrc haev ha2 hex hf5 hf17 hf257 hf65537 hdon
  have h3n : 3 ∣ n := (by decide : 3 ∣ 3 ^ 2).trans ((hS 3).mp h3S).2.2
  by_cases he3_2 : n.factorization 3 = 2
  · obtain ⟨q, hqpf, hq2, hq3, hqo, h8or3⟩ := hdon
    obtain ⟨hq27, hq9e, hqboth, hq5, hall2⟩ :=
      e3_eq_two_props hn hS he3_2 hqpf hq3 hqo h8or3
    have h5n : 5 ∣ n := hm4 (by omega)
    have h5pf : 5 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn.2.ne'⟩
    by_cases ha4 : padicValNat 2 n % 4 = 2
    · have h5S : 5 ∈ S := (hS 5).mpr ⟨by norm_num, by decide,
        sq_dvd_of_mod24_five hn h3n (by norm_num) (by decide) ha4 (by omega)
          (by norm_num) (by omega)⟩
      have hq5' : q = 5 → n.factorization 5 % 6 = 3 ∧ 7 ∣ n :=
        fun heq => ⟨(hq5 heq).1, (hq5 heq).2.1⟩
      have hqne5 : q ≠ 5 → n.factorization 5 % 2 = 0 :=
        fun hne => (hall2 5 h5pf (by decide) hne.symm (by decide)).2
      exact (h1 n hn S hS hcard hna h3S h5S he3_2 ha4 hsrc
        ⟨q, hqpf, hq2, hq3, hqo, h8or3, hq27, hq9e, hqboth, hq5', hqne5, hall2⟩).trans
        (le_max_left _ _)
    · have ha40 : padicValNat 2 n % 4 = 0 := by omega
      have ha4ge : 4 ≤ padicValNat 2 n := by omega
      obtain ⟨c, hcpf, hc2, hc3, hcdvd⟩ := hex
      have hcq : c = q ∨ (c ∈ S ∧ n.factorization c % 2 = 0) := by
        by_cases hceq : c = q
        · exact Or.inl hceq
        · exact Or.inr (hall2 c hcpf hc2 hceq hc3)
      exact (h2 n hn S hS hcard hna h3S h5n he3_2 ha40 ha4ge hf17 hf257 hf65537 hsrc
        ⟨q, hqpf, hq2, hq3, hqo, h8or3, hq27, hq9e, hqboth, hq5, hall2,
          ⟨c, hcpf, hc2, hc3, hcdvd, hcq⟩⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · have he3_3 : 3 ≤ n.factorization 3 := by omega
    have hcoll5 : padicValNat 2 n % 4 = 2 → n.factorization 3 % 4 = 2 → 5 ∈ S ∧
        ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 24 = 5 ∧
          p / 4 ∣ padicValNat 2 n / 2 ∧ p / 4 ∣ n.factorization 3 / 2) → T.card + 1 ≤ S.card := by
      intro ha4 he4
      have h5S : 5 ∈ S := (hS 5).mpr ⟨by norm_num, by decide,
        sq_dvd_of_mod24_five hn h3n (by norm_num) (by decide) ha4 he4 (by norm_num) (by norm_num)⟩
      refine ⟨h5S, fun T hT => ?_⟩
      have hsub : insert 3 T ⊆ S := by
        intro p hpT
        rcases Finset.mem_insert.mp hpT with rfl | hpT
        · exact h3S
        · obtain ⟨hpp, hp24, hda, hde⟩ := hT p hpT
          exact (hS p).mpr ⟨hpp, by omega,
            sq_dvd_of_mod24_five hn h3n hpp hp24 ha4 he4 hda hde⟩
      have h3not : 3 ∉ T := fun hm => by
        have := (hT 3 hm).2.1
        norm_num at this
      simpa [Finset.card_insert_of_notMem h3not] using Finset.card_le_card hsub
    have hcoll17 : padicValNat 2 n % 8 = 4 → n.factorization 3 % 16 = 8 → 17 ∈ S :=
      fun ha8 he16 => seventeen_mem_S_of_mod hn hS h3S ha8 he16
    exact (h3 n hn S hS hcard hna h3S he3_3 hm4 hm8 hm16 hm6 hm10 hm14 hsrc haev ha2 hex
      hf5 hf17 hf257 hf65537 hcoll5 hcoll17 hdon).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R2
