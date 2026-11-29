import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R3 of step Erdos1052.erdos_1052.R4.H1.R1.H3
-- Credit: @joffewilliam

/-!
# Quadratic Residue Obstruction (-1 mod p) and Feeder-Exponent Parity Split for Repeated-Fed Primes

Reduces `Erdos1052.erdos_1052.R4.H1.R1.H3` (uniform bound on simple odd primes `p ∥ n` fed by a
repeated odd prime power `q ^ e ∥ n`, `2 ≤ e`, `p ∣ 1 + q ^ e`) by proving unconditionally:

1. **Graham 3-adic elimination (`p ≡ 2 (mod 3)`)**: via `OMA.R_Erdos1052_erdos_1052_R4.balance_eq`,
   all simple odd primes `p ∥ n` with `p % 3 = 2` satisfy `3 ∣ 1 + p` and are unconditionally
   bounded in count by `n.factorization 3`.
2. **Even-exponent quadratic residue obstruction (`-1` is a square mod `p`)**: whenever an odd
   prime `p` divides `1 + q ^ e` with `Even e` (`e = 2k`), we have `(q ^ k : ZMod p) ^ 2 = -1`,
   forcing `p % 4 = 1` by `ZMod.exists_sq_eq_neg_one_iff`. Outside `{3}` and `p % 3 = 2`, every
   even-exponent-fed simple prime satisfies `p % 12 = 1`, `13 ≤ p`, and `(1 + p).factorization 2 = 1`.
3. **Odd-exponent feeder factorization (`3 ≤ e`, `Odd e`)**: whenever `Odd e` and `2 ≤ e`, we
   have `3 ≤ e` and `1 + q ∣ 1 + q ^ e` (proved directly by pure-`ring` induction), with every
   surviving simple prime satisfying `p % 3 = 1` and `7 ≤ p`.

This splits `Erdos1052.erdos_1052.R4.H1.R1.H3` cleanly into three disjoint arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 3` (paying for all `p ≡ 2 (mod 3)` simple primes);
- `H2`: uniform bound on simple primes `p ≡ 1 (mod 12)` (`13 ≤ p`, `v_2(1 + p) = 1`) fed by an
  even-exponent repeated odd prime power `q ^ e`;
- `H3`: uniform bound on simple primes `p ≡ 1 (mod 3)` (`7 ≤ p`) fed by an odd-exponent repeated
  odd prime power `q ^ e` (`3 ≤ e`, `1 + q ∣ 1 + q ^ e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R3

open Finset
open scoped BigOperators

/-- Uniform bound on the 3-adic valuation of a unitary perfect number (paying for all simple odd
primes `p ≡ 2 (mod 3)` dividing `n`). -/
def H1 : Prop :=
  ∃ E₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 ≤ E₃

/-- Uniform bound on simple odd primes `p ≡ 1 (mod 12)` (`13 ≤ p`, `v_2(1 + p) = 1`) fed by an
even-exponent repeated odd prime power `q ^ e ∥ n` (`2 ≤ e`, `Even e`, `2 * p ≤ 1 + q ^ e`). -/
def H2 : Prop :=
  ∃ Cₑ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p % 12 = 1 ∧ 13 ≤ p ∧ n.factorization p = 1 ∧ (1 + p).factorization 2 = 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
          2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)).card ≤ Cₑ

/-- Uniform bound on simple odd primes `p ≡ 1 (mod 3)` (`7 ≤ p`) fed by an odd-exponent repeated
odd prime power `q ^ e ∥ n` (`3 ≤ e`, `Odd e`, `1 + q ∣ 1 + q ^ e`, `2 * p ≤ 1 + q ^ e`). -/
def H3 : Prop :=
  ∃ Cₒ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p % 3 = 1 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
          1 + q ∣ 1 + q ^ n.factorization q ∧
          2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)).card ≤ Cₒ

lemma mod_four_eq_one_of_dvd_one_add_even_pow {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) (hdvd : p ∣ 1 + q ^ e) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  have hz : ((1 + q ^ (k + k) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + q ^ (k + k)) p).mpr hdvd
  have hsq : (-1 : ZMod p) = (q : ZMod p) ^ k * (q : ZMod p) ^ k := by
    have h1 : (1 : ZMod p) + (q : ZMod p) ^ k * (q : ZMod p) ^ k = 0 := by
      push_cast at hz
      rw [pow_add] at hz
      exact hz
    linear_combination -h1
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(q : ZMod p) ^ k, hsq⟩
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  omega

lemma one_add_dvd_one_add_odd_pow {q e : ℕ} (he : Odd e) :
    1 + q ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  cases q with
  | zero => simp
  | succ t =>
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep : 1 + (t + 1) ^ (2 * (j + 1) + 1) =
          (1 + (t + 1) ^ (2 * j + 1)) + (1 + (t + 1)) * ((t + 1) ^ (2 * j + 1) * t) := by ring
      rw [hstep]
      exact dvd_add ih (dvd_mul_right _ _)

lemma v2_one_add_eq_one_of_mod4_one {p : ℕ} (hp : p % 4 = 1) :
    (1 + p).factorization 2 = 1 := by
  have h2 : 2 ^ 1 ∣ 1 + p := by omega
  have h4 : ¬ 2 ^ 2 ∣ 1 + p := by omega
  have hge : 1 ≤ (1 + p).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2
  have hlt : (1 + p).factorization 2 < 2 := by
    by_contra hle
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
  omega

lemma three_adic_simple_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 := by
  set T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hfac
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, he1, hmod⟩ := Finset.mem_filter.mp hp
      rw [he1, pow_one]
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization 3 := hfac

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H3 := by
  rintro ⟨E3, hE3⟩ ⟨Ce, hCe⟩ ⟨Co, hCo⟩
  refine ⟨1 + E3 + Ce + Co, fun n hn ha1 => ?_⟩
  set S := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)
  set T3 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)
  set Se := n.primeFactors.filter
    (fun p => p % 12 = 1 ∧ 13 ≤ p ∧ n.factorization p = 1 ∧ (1 + p).factorization 2 = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
        2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)
  set So := n.primeFactors.filter
    (fun p => p % 3 = 1 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        1 + q ∣ 1 + q ^ n.factorization q ∧
        2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)
  have hsub : S ⊆ ({3} : Finset ℕ) ∪ T3 ∪ Se ∪ So := by
    intro p hp
    obtain ⟨hpm, hp2, he1, q, hqm, hq2, hqe2, h2p, hdvd⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpge2 := hpp.two_le
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hp3 : p = 3
    · left; left; left; exact hp3
    · have hmod3_ne0 : p % 3 ≠ 0 := by
        intro h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      by_cases hmod3_2 : p % 3 = 2
      · left; left; right
        exact Finset.mem_filter.mpr ⟨hpm, he1, hmod3_2⟩
      · have hmod3_1 : p % 3 = 1 := by omega
        by_cases hqev : Even (n.factorization q)
        · left; right
          have hmod4 : p % 4 = 1 :=
            mod_four_eq_one_of_dvd_one_add_even_pow hpp hp2 hqev hdvd
          have hmod12 : p % 12 = 1 := by omega
          have hp13 : 13 ≤ p := by omega
          exact Finset.mem_filter.mpr ⟨hpm, hmod12, hp13, he1,
            v2_one_add_eq_one_of_mod4_one hmod4, q, hqm, hq2, hqe2, hqev, h2p, hdvd⟩
        · right
          have hqodd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hqev
          have hqe3 : 3 ≤ n.factorization q := by
            obtain ⟨k, hk⟩ := hqodd
            omega
          have hp7 : 7 ≤ p := by
            obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
            omega
          exact Finset.mem_filter.mpr ⟨hpm, hmod3_1, hp7, he1, q, hqm, hq2, hqe3, hqodd,
            one_add_dvd_one_add_odd_pow hqodd, h2p, hdvd⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3 ∪ Se) So
  have hc3 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3) Se
  have hc4 := Finset.card_union_le ({3} : Finset ℕ) T3
  rw [Finset.card_singleton] at hc4
  have hT3 : T3.card ≤ E3 := (three_adic_simple_bound hn).trans (hE3 n hn)
  have hSe : Se.card ≤ Ce := hCe n hn ha1
  have hSo : So.card ≤ Co := hCo n hn ha1
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R3
