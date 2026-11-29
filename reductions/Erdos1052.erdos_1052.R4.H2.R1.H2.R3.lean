import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R4.H2.R1.H2
-- Credit: @joffewilliam

/-!
# Graham 3-Adic Conservation and Mod-12 Dichotomy for Odd-Exponent Repeated Primes

Reduces `Erdos1052.erdos_1052.R4.H2.R1.H2` (uniform bound on odd-exponent repeated odd prime
factors `q ^ e ∥ n` with `3 ≤ e`, `Odd e`) by establishing unconditionally:

1. **Graham 3-adic valuation bound for `q ≡ 2 (mod 3)`**: every odd prime `q ≡ 2 (mod 3)` with
   `Odd e` satisfies `3 ∣ 1 + q ^ e`, contributing at least `1` to `n.factorization 3` via the
   unitary balance identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. Hence
   all such repeated odd-exponent primes are bounded unconditionally in count by `n.factorization 3`.
2. **Mod-12 arithmetic dichotomy for `q ≡ 1 (mod 3)`** (outside the single prime `q = 3`):
   - If `q % 12 = 7` (so `q % 4 = 3`), then `4 ∣ 1 + q ∣ 1 + q ^ e`, forcing
     `2 ≤ (1 + q ^ e).factorization 2`, `7 ≤ q`, and `343 ≤ q ^ e`.
   - If `q % 12 = 1` (so `q % 4 = 1`), then `(1 + q) % 4 = 2`, forcing exact 2-adic valuation
     `(1 + q ^ e).factorization 2 = (1 + q).factorization 2 = 1`, `13 ≤ q`, and `2197 ≤ q ^ e`.

This splits `Erdos1052.erdos_1052.R4.H2.R1.H2` into three sharp disjoint arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 3` (covering all `q ≡ 2 (mod 3)` odd-exponent powers);
- `H2`: uniform bound on `q % 12 = 7` odd-exponent powers (`2 ≤ v_2(1 + q^e)`, `343 ≤ q^e`);
- `H3`: uniform bound on `q % 12 = 1` odd-exponent powers (`v_2(1 + q^e) = 1`, `2197 ≤ q^e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3

open Finset
open scoped BigOperators

/-- Uniform bound on the 3-adic valuation of a unitary perfect number (which unconditionally bounds
all odd-exponent repeated prime factors `q ≡ 2 (mod 3)`). -/
def H1 : Prop :=
  ∃ E₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 ≤ E₃

/-- Uniform bound on odd-exponent repeated prime factors `q ≡ 7 (mod 12)` (`3 ≤ e`, `Odd e`,
`7 ≤ q`, `343 ≤ q ^ e`, `2 ≤ (1 + q ^ e).factorization 2`). -/
def H2 : Prop :=
  ∃ B₇ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun q => q % 12 = 7 ∧ 7 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        343 ≤ q ^ n.factorization q ∧ 2 ≤ (1 + q ^ n.factorization q).factorization 2)).card ≤ B₇

/-- Uniform bound on odd-exponent repeated prime factors `q ≡ 1 (mod 12)` (`3 ≤ e`, `Odd e`,
`13 ≤ q`, `2197 ≤ q ^ e`, `(1 + q ^ e).factorization 2 = 1`). -/
def H3 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun q => q % 12 = 1 ∧ 13 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        2197 ≤ q ^ n.factorization q ∧ (1 + q ^ n.factorization q).factorization 2 = 1)).card ≤ B₁

lemma three_dvd_one_add_pow_of_mod3_two_odd {q e : ℕ} (hq : q % 3 = 2) (he : Odd e) :
    3 ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hsq : q ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hq]
  have hmod : ∀ m : ℕ, q ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => simpa using hq
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]
  have := hmod k
  omega

lemma three_adic_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤
      n.factorization 3 := by
  set T := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hfac
  calc
    T.card = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, (1 + q ^ n.factorization q).factorization 3 := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp hq
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
        (three_dvd_one_add_pow_of_mod3_two_odd hmod hodd)
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization 3 := hfac

lemma v2_one_add_eq_one_of_mod4_one {q : ℕ} (hq : q % 4 = 1) :
    (1 + q).factorization 2 = 1 := by
  have h2 : 2 ^ 1 ∣ 1 + q := by omega
  have h4 : ¬ 2 ^ 2 ∣ 1 + q := by omega
  have hge : 1 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2
  have hlt : (1 + q).factorization 2 < 2 := by
    by_contra hle
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
  omega

lemma two_le_v2_one_add_of_mod4_three {q : ℕ} (hq : q % 4 = 3) :
    2 ≤ (1 + q).factorization 2 := by
  have h4 : 2 ^ 2 ∣ 1 + q := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H2 := by
  rintro ⟨E3, hE3⟩ ⟨B7, hB7⟩ ⟨B1, hB1⟩
  refine ⟨1 + E3 + B7 + B1, fun n hn => ?_⟩
  set S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)
  set T3 := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  set A7 := n.primeFactors.filter
    (fun q => q % 12 = 7 ∧ 7 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      343 ≤ q ^ n.factorization q ∧ 2 ≤ (1 + q ^ n.factorization q).factorization 2)
  set A1 := n.primeFactors.filter
    (fun q => q % 12 = 1 ∧ 13 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      2197 ≤ q ^ n.factorization q ∧ (1 + q ^ n.factorization q).factorization 2 = 1)
  have hsub : S ⊆ ({3} : Finset ℕ) ∪ T3 ∪ A7 ∪ A1 := by
    intro q hq
    obtain ⟨hqm, hq2, he3, hodd, _, hv2eq⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hqge2 := hqp.two_le
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hq3 : q = 3
    · left; left; left; exact hq3
    · have hmod3_ne0 : q % 3 ≠ 0 := by
        intro h0
        exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      have hqodd : q % 2 = 1 := by
        obtain ⟨k, hk⟩ := hqp.odd_of_ne_two hq2
        omega
      by_cases hmod3_2 : q % 3 = 2
      · left; left; right
        exact Finset.mem_filter.mpr ⟨hqm, hmod3_2, hodd⟩
      · have hmod3_1 : q % 3 = 1 := by omega
        have hmod12 : q % 12 = 1 ∨ q % 12 = 7 := by omega
        rcases hmod12 with h1 | h7
        · right
          have hq13 : 13 ≤ q := by
            have : q ≠ 1 := by omega
            omega
          have h2197 : 2197 ≤ q ^ n.factorization q := by
            calc
              2197 = 13 ^ 3 := by decide
              _ ≤ q ^ 3 := Nat.pow_le_pow_left hq13 3
              _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos he3
          have hv2 : (1 + q ^ n.factorization q).factorization 2 = 1 := by
            rw [hv2eq]
            exact v2_one_add_eq_one_of_mod4_one (by omega)
          exact Finset.mem_filter.mpr ⟨hqm, h1, hq13, he3, hodd, h2197, hv2⟩
        · left; right
          have hq7 : 7 ≤ q := by omega
          have h343 : 343 ≤ q ^ n.factorization q := by
            calc
              343 = 7 ^ 3 := by decide
              _ ≤ q ^ 3 := Nat.pow_le_pow_left hq7 3
              _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos he3
          have hv2 : 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
            rw [hv2eq]
            exact two_le_v2_one_add_of_mod4_three (by omega)
          exact Finset.mem_filter.mpr ⟨hqm, h7, hq7, he3, hodd, h343, hv2⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3 ∪ A7) A1
  have hc3 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3) A7
  have hc4 := Finset.card_union_le ({3} : Finset ℕ) T3
  rw [Finset.card_singleton] at hc4
  have hT3 : T3.card ≤ E3 := (three_adic_bound hn).trans (hE3 n hn)
  have hA7 : A7.card ≤ B7 := hB7 n hn
  have hA1 : A1.card ≤ B1 := hB1 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3
