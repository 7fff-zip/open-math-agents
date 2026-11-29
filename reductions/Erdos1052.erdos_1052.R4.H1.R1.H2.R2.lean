import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R4.H1.R1.H2
-- Credit: @joffewilliam

/-!
# 3/5-Adic Sieving, Cunningham-Chain Exact Links, and 4x/6x Multiplicative Descent for Simple-Fed Primes

Reduces `Erdos1052.erdos_1052.R4.H1.R1.H2` (uniform bound on simple odd primes `p ∥ n` fed by a
strictly larger simple odd prime `q ∥ n` with `p ∣ 1 + q`) by proving unconditionally:

1. **3-adic and 5-adic valuation elimination (`q_adic_simple_bound`)**: via
   `OMA.R_Erdos1052_erdos_1052_R4.balance_eq`, every simple odd prime `p ∥ n` with `3 ∣ 1 + p`
   (i.e. `p % 3 = 2`) is paid for by `n.factorization 3`, and every simple odd prime with
   `5 ∣ 1 + p` is paid for by `n.factorization 5`.
2. **Mod-4 feeder dichotomy and Cunningham-chain / 6x-descent split**: for every remaining
   simple odd prime `p ≥ 7` (`p % 3 = 1`, `¬ 5 ∣ 1 + p`) fed by a simple odd prime `q ∥ n` with
   `p ∣ 1 + q`:
   - If `q % 4 = 3`, then `4 ∣ 1 + q` and `Nat.Coprime 4 p`, forcing `4 * p ∣ 1 + q` and hence
     a strict **4x descent** `4 * p ≤ 1 + q` with `2 ≤ (1 + q).factorization 2`.
   - If `q % 4 = 1`, then `(1 + q).factorization 2 = 1`, so `1 + q = 2 * p * k` with `Odd k`;
     hence either `k = 1` (**exact Cunningham link** `q = 2 * p - 1`, forcing `q % 12 = 1` and
     `13 ≤ q`), or `3 ≤ k` (**6x multiplicative descent** `6 * p ≤ 1 + q`).

This splits `Erdos1052.erdos_1052.R4.H1.R1.H2` cleanly into three arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 3 + n.factorization 5`;
- `H2`: uniform bound on exact Cunningham links `q = 2 * p - 1` (`p % 3 = 1`, `q % 12 = 1`,
  `p ∥ n`, `q ∥ n`);
- `H3`: uniform bound on strict 4x-descent simple-fed primes (`4 * p ≤ 1 + q`, `p ∣ 1 + q`,
  `p % 3 = 1`, `¬ 5 ∣ 1 + p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R2

open Finset
open scoped BigOperators

/-- Uniform bound on `v_3(n) + v_5(n)` for unitary perfect numbers (paying for all simple odd
primes `p` with `3 ∣ 1 + p` or `5 ∣ 1 + p`). -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 + n.factorization 5 ≤ E

/-- Uniform bound on exact Cunningham-linked simple odd primes `p ∥ n` (`p % 3 = 1`, `7 ≤ p`,
`¬ 5 ∣ 1 + p`) with `q = 2 * p - 1` also a simple odd prime of `n` (`q % 12 = 1`, `13 ≤ q`). -/
def H2 : Prop :=
  ∃ C₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p % 3 = 1 ∧ 7 ≤ p ∧ ¬ 5 ∣ 1 + p ∧ n.factorization p = 1 ∧
        2 * p - 1 ∈ n.primeFactors ∧ (2 * p - 1) % 12 = 1 ∧
        n.factorization (2 * p - 1) = 1)).card ≤ C₁

/-- Uniform bound on strict 4x-descent simple-fed odd primes `p ∥ n` (`p % 3 = 1`, `7 ≤ p`,
`¬ 5 ∣ 1 + p`) fed by a simple odd prime `q ∥ n` with `4 * p ≤ 1 + q` and `p ∣ 1 + q`. -/
def H3 : Prop :=
  ∃ C₄ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p % 3 = 1 ∧ 7 ≤ p ∧ ¬ 5 ∣ 1 + p ∧ n.factorization p = 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q = 1 ∧
          4 * p ≤ 1 + q ∧ p ∣ 1 + q)).card ≤ C₄

lemma q_adic_simple_bound {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) :
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ r ∣ 1 + p)).card ≤
      n.factorization r := by
  set T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ r ∣ 1 + p)
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization r) hprod
  have hrndvd2 : ¬ r ∣ 2 := fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hrndvd2, zero_add] at hfac
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization r := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, he1, hdvd⟩ := Finset.mem_filter.mp hp
      rw [he1, pow_one]
      exact (hr.dvd_iff_one_le_factorization (by positivity)).mp hdvd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization r := hfac

lemma cunningham_or_four_mul_descent {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : p ∣ 1 + q) :
    (q = 2 * p - 1 ∧ q % 4 = 1) ∨ 4 * p ≤ 1 + q := by
  obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two hp2
  obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two hq2
  have h2dvd : 2 ∣ 1 + q := by omega
  have hcop2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have h2p_dvd : 2 * p ∣ 1 + q := hcop2p.mul_dvd_of_dvd_of_dvd h2dvd hdvd
  obtain ⟨m, hm⟩ := h2p_dvd
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  by_cases hm1 : m = 1
  · left
    subst hm1
    rw [mul_one] at hm
    have hq_eq : q = 2 * p - 1 := by omega
    have hq_mod4 : q % 4 = 1 := by omega
    exact ⟨hq_eq, hq_mod4⟩
  · right
    have hm2 : 2 ≤ m := by omega
    have h4 : 4 * p ≤ 2 * p * m := by nlinarith
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H2 := by
  rintro ⟨E, hE⟩ ⟨C1, hC1⟩ ⟨C4, hC4⟩
  refine ⟨1 + E + C1 + C4, fun n hn ha1 => ?_⟩
  set S := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ n.factorization q = 1 ∧
        2 * p ≤ 1 + q ∧ p ∣ 1 + q)
  set T3 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3 ∣ 1 + p)
  set T5 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 5 ∣ 1 + p)
  set Sc := n.primeFactors.filter
    (fun p => p % 3 = 1 ∧ 7 ≤ p ∧ ¬ 5 ∣ 1 + p ∧ n.factorization p = 1 ∧
      2 * p - 1 ∈ n.primeFactors ∧ (2 * p - 1) % 12 = 1 ∧
      n.factorization (2 * p - 1) = 1)
  set S4 := n.primeFactors.filter
    (fun p => p % 3 = 1 ∧ 7 ≤ p ∧ ¬ 5 ∣ 1 + p ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q = 1 ∧
        4 * p ≤ 1 + q ∧ p ∣ 1 + q)
  have hsub : S ⊆ ({3} : Finset ℕ) ∪ T3 ∪ T5 ∪ Sc ∪ S4 := by
    intro p hp
    obtain ⟨hpm, hp2, he1, q, hqm, hq2, _, hqe1, _, hdvd⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hpge2 := hpp.two_le
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hp3 : p = 3
    · left; left; left; left; exact hp3
    · by_cases h3 : 3 ∣ 1 + p
      · left; left; left; right
        exact Finset.mem_filter.mpr ⟨hpm, he1, h3⟩
      · by_cases h5 : 5 ∣ 1 + p
        · left; left; right
          exact Finset.mem_filter.mpr ⟨hpm, he1, h5⟩
        · have hmod3_ne0 : p % 3 ≠ 0 := by
            intro h0
            exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
              (Nat.dvd_of_mod_eq_zero h0)).symm
          have hmod3 : p % 3 = 1 := by omega
          have hpodd : p % 2 = 1 := by
            obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
            omega
          have hp7 : 7 ≤ p := by omega
          rcases cunningham_or_four_mul_descent hpp hp2 hqp hq2 hdvd with ⟨hq_eq, hq4⟩ | h4p
          · left; right
            have hq12 : (2 * p - 1) % 12 = 1 := by omega
            exact Finset.mem_filter.mpr ⟨hpm, hmod3, hp7, h5, he1,
              hq_eq ▸ hqm, hq12, hq_eq ▸ hqe1⟩
          · right
            exact Finset.mem_filter.mpr ⟨hpm, hmod3, hp7, h5, he1,
              q, hqm, hq2, hqe1, h4p, hdvd⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3 ∪ T5 ∪ Sc) S4
  have hc3 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3 ∪ T5) Sc
  have hc4 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3) T5
  have hc5 := Finset.card_union_le ({3} : Finset ℕ) T3
  rw [Finset.card_singleton] at hc5
  have hT3 : T3.card ≤ n.factorization 3 := q_adic_simple_bound hn (by decide) (by decide)
  have hT5 : T5.card ≤ n.factorization 5 := q_adic_simple_bound hn (by decide) (by decide)
  have hEv := hE n hn
  have hSc : Sc.card ≤ C1 := hC1 n hn ha1
  have hS4 : S4.card ≤ C4 := hC4 n hn ha1
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R2
