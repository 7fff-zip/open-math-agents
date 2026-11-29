import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H2.R1.H1
-- Credit: @joffewilliam

/-!
# 5-Adic Valuation Conservation and Mod-4 Exponent / Mod-5 Residue Splitting for Even-Exponent Primes

Reduces `Erdos1052.erdos_1052.R4.H2.R1.H1` (uniform bound on even-exponent repeated odd prime
factors `q ^ e ∥ n` with `2 ≤ e`, `Even e`) by establishing unconditionally:

1. **Mod-8 congruence for every even odd-prime power**: for every odd prime `q` and even `e`,
   `q ^ e % 8 = 1`, hence `(1 + q ^ e) % 8 = 2`.
2. **5-adic Graham bound for `e % 4 = 2` and `q % 5 ∈ {2, 3}`**: whenever `q % 5 = 2 ∨ q % 5 = 3`
   and `e % 4 = 2`, `q ^ e % 5 = 4`, so `5 ∣ 1 + q ^ e`. Each such prime contributes at least `1`
   to `(∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 = n.factorization 5`,
   bounding their total count unconditionally by `n.factorization 5`.
3. **Sharp lower bounds and 5-adic exclusion on the remaining two classes** (outside `q = 5`):
   - If `4 ∣ e` (with `2 ≤ e`, so `4 ≤ e`): `q ^ e % 5 = 1`, `¬ 5 ∣ 1 + q ^ e`, and `81 ≤ q ^ e`.
   - If `e % 4 = 2` and `q % 5 = 1 ∨ q % 5 = 4`: `q ^ e % 5 = 1`, `¬ 5 ∣ 1 + q ^ e`, `11 ≤ q`,
     and `121 ≤ q ^ e`.

This splits `Erdos1052.erdos_1052.R4.H2.R1.H1` into three disjoint arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 5` (paying for all `e % 4 = 2`, `q % 5 ∈ {2, 3}`);
- `H2`: uniform bound on `4 ∣ v_q(n)` repeated odd primes (`81 ≤ q ^ e`, `¬ 5 ∣ 1 + q ^ e`);
- `H3`: uniform bound on `v_q(n) % 4 = 2`, `q % 5 ∈ {1, 4}` primes (`121 ≤ q ^ e`, `¬ 5 ∣ 1 + q ^ e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the 5-adic valuation of a unitary perfect number (which unconditionally bounds
all odd primes with `v_q(n) % 4 = 2` and `q % 5 ∈ {2, 3}`). -/
def H1 : Prop :=
  ∃ E₅ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 5 ≤ E₅

/-- Uniform bound on odd prime factors `q ≠ 5` with `4 ∣ v_q(n)` (`81 ≤ q ^ e`,
`(1 + q ^ e) % 8 = 2`, `¬ 3 ∣ 1 + q ^ e`, `¬ 5 ∣ 1 + q ^ e`). -/
def H2 : Prop :=
  ∃ B₄ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ≤ n.factorization q ∧ 4 ∣ n.factorization q ∧
        81 ≤ q ^ n.factorization q ∧ (1 + q ^ n.factorization q) % 8 = 2 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q)).card ≤ B₄

/-- Uniform bound on odd prime factors `q ≡ 1, 4 (mod 5)` with `v_q(n) % 4 = 2`
(`11 ≤ q`, `121 ≤ q ^ e`, `(1 + q ^ e) % 8 = 2`, `¬ 3 ∣ 1 + q ^ e`, `¬ 5 ∣ 1 + q ^ e`). -/
def H3 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
        (q % 5 = 1 ∨ q % 5 = 4) ∧ 121 ≤ q ^ n.factorization q ∧
        (1 + q ^ n.factorization q) % 8 = 2 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q)).card ≤ B₂

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma pow_four_mod_five {q : ℕ} (hq : q % 5 ≠ 0) : q ^ 4 % 5 = 1 := by
  have hcases : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  have hq4 : q ^ 4 % 5 = ((q % 5) ^ 4) % 5 := by rw [Nat.pow_mod]
  rcases hcases with h | h | h | h <;> (rw [hq4, h]; norm_num)

lemma not_five_dvd_one_add_of_four_dvd {q e : ℕ} (hq : q % 5 ≠ 0) (he : 4 ∣ e) :
    ¬ 5 ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h4 := pow_four_mod_five hq
  have hmod : ∀ m : ℕ, q ^ (4 * m) % 5 = 1 := by
    intro m
    rw [pow_mul]
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, h4]
  have := hmod k
  omega

lemma not_five_dvd_one_add_of_mod5_one_or_four {q e : ℕ}
    (hq : q % 5 = 1 ∨ q % 5 = 4) (he : Even e) :
    ¬ 5 ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hsq : q ^ 2 % 5 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases hq with h | h <;> rw [h]
  have hmod : ∀ m : ℕ, q ^ (2 * m) % 5 = 1 := by
    intro m
    rw [pow_mul]
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hk := hmod k
  rw [show k + k = 2 * k by omega]
  omega

lemma five_dvd_one_add_of_mod5_two_or_three {q e : ℕ}
    (hq : q % 5 = 2 ∨ q % 5 = 3) (he : e % 4 = 2) :
    5 ∣ 1 + q ^ e := by
  have hq0 : q % 5 ≠ 0 := by omega
  have h4 := pow_four_mod_five hq0
  have hsq : q ^ 2 % 5 = 4 := by
    rw [sq, Nat.mul_mod]
    rcases hq with h | h <;> rw [h]
  have heq : e = 4 * (e / 4) + 2 := by omega
  rw [heq, pow_add, pow_mul]
  have h4k : ∀ k : ℕ, (q ^ 4) ^ k % 5 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, h4]
  have hmod : ((q ^ 4) ^ (e / 4) * q ^ 2) % 5 = 4 := by
    rw [Nat.mul_mod, h4k (e / 4), hsq]
  omega

lemma prime_ge_eleven_of_odd_mod5_one_or_four {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hmod : q % 5 = 1 ∨ q % 5 = 4) : 11 ≤ q := by
  have hge2 := hq.two_le
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  by_contra hlt
  have hq9 : q = 9 := by omega
  subst hq9
  exact (by decide : ¬ Nat.Prime 9) hq

lemma five_adic_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ n.factorization q % 4 = 2 ∧ (q % 5 = 2 ∨ q % 5 = 3))).card ≤
      n.factorization 5 := by
  set T := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ n.factorization q % 4 = 2 ∧ (q % 5 = 2 ∨ q % 5 = 3))
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 5) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at hfac
  have h5p : Nat.Prime 5 := by decide
  calc
    T.card = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, (1 + q ^ n.factorization q).factorization 5 := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨_, _, he, hmod⟩ := Finset.mem_filter.mp hq
      exact (h5p.dvd_iff_one_le_factorization (by positivity)).mp
        (five_dvd_one_add_of_mod5_two_or_three hmod he)
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 5 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization 5 := hfac

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H1 := by
  rintro ⟨E5, hE5⟩ ⟨B4, hB4⟩ ⟨B2, hB2⟩
  refine ⟨1 + E5 + B4 + B2, fun n hn => ?_⟩
  set S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
      (1 + q ^ n.factorization q).factorization 2 = 1 ∧ ¬ 3 ∣ 1 + q ^ n.factorization q)
  set T5 := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ n.factorization q % 4 = 2 ∧ (q % 5 = 2 ∨ q % 5 = 3))
  set A4 := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ≤ n.factorization q ∧ 4 ∣ n.factorization q ∧
      81 ≤ q ^ n.factorization q ∧ (1 + q ^ n.factorization q) % 8 = 2 ∧
      ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q)
  set A2 := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
      (q % 5 = 1 ∨ q % 5 = 4) ∧ 121 ≤ q ^ n.factorization q ∧
      (1 + q ^ n.factorization q) % 8 = 2 ∧
      ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q)
  have h5p : Nat.Prime 5 := by decide
  have hsub : S ⊆ ({5} : Finset ℕ) ∪ T5 ∪ A4 ∪ A2 := by
    intro q hq
    obtain ⟨hqm, hq2, he2, hev, _, hnot3⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hqodd : Odd q := hqp.odd_of_ne_two hq2
    have hmod8 : (1 + q ^ n.factorization q) % 8 = 2 := one_add_even_pow_mod_eight hqodd hev
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hq5 : q = 5
    · left; left; left; exact hq5
    · have hqmod0 : q % 5 ≠ 0 := by
        intro h0
        have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
        exact hq5 ((Nat.prime_dvd_prime_iff_eq h5p hqp).mp hd).symm
      have he4 : 4 ∣ n.factorization q ∨ n.factorization q % 4 = 2 := by
        obtain ⟨k, hk⟩ := hev
        omega
      rcases he4 with hd4 | hm4
      · left; right
        have hege4 : 4 ≤ n.factorization q := by
          obtain ⟨k, hk⟩ := hd4
          omega
        have hq3 : 3 ≤ q := by have := hqp.two_le; omega
        have h81 : 81 ≤ q ^ n.factorization q := by
          calc
            81 = 3 ^ 4 := by decide
            _ ≤ q ^ 4 := Nat.pow_le_pow_left hq3 4
            _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos hege4
        exact Finset.mem_filter.mpr ⟨hqm, hq2, hq5, hege4, hd4, h81, hmod8, hnot3,
          not_five_dvd_one_add_of_four_dvd hqmod0 hd4⟩
      · have hmodcases : (q % 5 = 2 ∨ q % 5 = 3) ∨ (q % 5 = 1 ∨ q % 5 = 4) := by omega
        rcases hmodcases with h23 | h14
        · left; left; right
          exact Finset.mem_filter.mpr ⟨hqm, hq2, hm4, h23⟩
        · right
          have hq11 : 11 ≤ q := prime_ge_eleven_of_odd_mod5_one_or_four hqp hq2 h14
          have h121 : 121 ≤ q ^ n.factorization q := by
            calc
              121 = 11 ^ 2 := by decide
              _ ≤ q ^ 2 := Nat.pow_le_pow_left hq11 2
              _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos he2
          exact Finset.mem_filter.mpr ⟨hqm, hq2, hq11, hm4, h14, h121, hmod8, hnot3,
            not_five_dvd_one_add_of_mod5_one_or_four h14 hev⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (({5} : Finset ℕ) ∪ T5 ∪ A4) A2
  have hc3 := Finset.card_union_le (({5} : Finset ℕ) ∪ T5) A4
  have hc4 := Finset.card_union_le ({5} : Finset ℕ) T5
  rw [Finset.card_singleton] at hc4
  have hT5 : T5.card ≤ E5 := (five_adic_bound hn).trans (hE5 n hn)
  have hA4 : A4.card ≤ B4 := hB4 n hn
  have hA2 : A2.card ≤ B2 := hB2 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1
