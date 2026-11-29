import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H3.R2 of step Erdos1052.erdos_1052.R4.H1.R3.H3
-- Credit: @joffewilliam

/-!
# 5-Adic Valuation Elimination and Mod-12 / 2-Adic Dichotomy for Simple 1-mod-3 Primes

Reduces `Erdos1052.erdos_1052.R4.H1.R3.H3` (uniform bound on the number of simple odd primes
`p ∥ n` congruent to `1 (mod 3)` in a unitary perfect number `n`) by establishing unconditionally:

1. **5-adic valuation bound for `p ≡ 4 (mod 5)`**: every simple odd prime `p ∥ n` with
   `p % 5 = 4` satisfies `5 ∣ 1 + p`, contributing at least `1` to `n.factorization 5` via the
   unitary balance identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. Hence
   all such primes are bounded unconditionally in count by `n.factorization 5`.
2. **Mod-12 / 2-adic dichotomy for the remaining `p ≡ 1 (mod 3)` primes (`p % 5 ≠ 4`)**:
   - If `p % 12 = 7` (i.e. `p % 4 = 3`), then `4 ∣ 1 + p`, so `2 ≤ (1 + p).factorization 2` and
     `7 ≤ p`; consequently `2` times their count is at most `n.factorization 2 + 1`.
   - If `p % 12 = 1` (i.e. `p % 4 = 1`), then `(1 + p) % 4 = 2`, so `(1 + p).factorization 2 = 1`
     and `13 ≤ p`.

This splits `Erdos1052.erdos_1052.R4.H1.R3.H3` cleanly into three disjoint arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 5` (covering all `p ≡ 4 (mod 5)` simple primes);
- `H2`: uniform bound on simple primes `p ≡ 7 (mod 12)` with `¬ 5 ∣ 1 + p`, `2 ≤ v_2(1 + p)`,
  and `2 * card ≤ n.factorization 2 + 1`;
- `H3`: uniform bound on simple primes `p ≡ 1 (mod 12)` with `¬ 5 ∣ 1 + p`, `v_2(1 + p) = 1`,
  and `13 ≤ p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2

open Finset
open scoped BigOperators

/-- Uniform bound on the 5-adic valuation of a unitary perfect number (which unconditionally bounds
all simple odd primes `p ≡ 4 (mod 5)` dividing `n`). -/
def H1 : Prop :=
  ∃ E₅ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 5 ≤ E₅

/-- Uniform bound on simple odd primes `p ≡ 7 (mod 12)` with `¬ 5 ∣ 1 + p` and `2 ≤ v_2(1 + p)`
(carrying the unconditional 2-adic packing cap `2 * card ≤ n.factorization 2 + 1`). -/
def H2 : Prop :=
  ∃ K₇ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S7 := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    2 * S7.card ≤ n.factorization 2 + 1 → S7.card ≤ K₇

/-- Uniform bound on simple odd primes `p ≡ 1 (mod 12)` with `¬ 5 ∣ 1 + p`, `13 ≤ p`, and
exact 2-adic valuation `(1 + p).factorization 2 = 1`. -/
def H3 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun p => p % 12 = 1 ∧ 13 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ (1 + p).factorization 2 = 1)).card ≤ K₁

lemma five_adic_simple_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 5 = 4)).card ≤
      n.factorization 5 := by
  set T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 5 = 4)
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 5) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at hfac
  have h5p : Nat.Prime 5 := by decide
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 5 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, he1, hmod⟩ := Finset.mem_filter.mp hp
      rw [he1, pow_one]
      exact (h5p.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization 5 := hfac

lemma two_mul_card_S7_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 * (n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)).card ≤
      n.factorization 2 + 1 := by
  set S7 := n.primeFactors.filter
    (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
      ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hfac
  calc
    2 * S7.card = ∑ _p ∈ S7, 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ S7, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, _, _, he1, _, hv2⟩ := Finset.mem_filter.mp hp
      rw [he1, pow_one]
      exact hv2
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 1 + n.factorization 2 := hfac
    _ = n.factorization 2 + 1 := add_comm _ _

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

lemma two_le_v2_one_add_of_mod4_three {p : ℕ} (hp : p % 4 = 3) :
    2 ≤ (1 + p).factorization 2 := by
  have h4 : 2 ^ 2 ∣ 1 + p := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H3 := by
  rintro ⟨E5, hE5⟩ ⟨K7, hK7⟩ ⟨K1, hK1⟩
  refine ⟨E5 + K7 + K1, fun n hn => ?_⟩
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)
  set T5 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 5 = 4)
  set S7 := n.primeFactors.filter
    (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
      ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
  set S1 := n.primeFactors.filter
    (fun p => p % 12 = 1 ∧ 13 ≤ p ∧ n.factorization p = 1 ∧
      ¬ 5 ∣ 1 + p ∧ (1 + p).factorization 2 = 1)
  have hsub : S ⊆ T5 ∪ S7 ∪ S1 := by
    intro p hp
    obtain ⟨hpm, hp2, he1, hmod3⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpge2 := hpp.two_le
    simp only [Finset.mem_union]
    by_cases hmod5 : p % 5 = 4
    · left; left
      exact Finset.mem_filter.mpr ⟨hpm, he1, hmod5⟩
    · have hnot5 : ¬ 5 ∣ 1 + p := by omega
      have hpodd : p % 2 = 1 := by
        obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
        omega
      have hmod12 : p % 12 = 1 ∨ p % 12 = 7 := by omega
      rcases hmod12 with h1 | h7
      · right
        have hp13 : 13 ≤ p := by omega
        exact Finset.mem_filter.mpr ⟨hpm, h1, hp13, he1, hnot5,
          v2_one_add_eq_one_of_mod4_one (by omega)⟩
      · left; right
        have hp7 : 7 ≤ p := by omega
        exact Finset.mem_filter.mpr ⟨hpm, h7, hp7, he1, hnot5,
          two_le_v2_one_add_of_mod4_three (by omega)⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (T5 ∪ S7) S1
  have hc3 := Finset.card_union_le T5 S7
  have hT5 : T5.card ≤ E5 := (five_adic_simple_bound hn).trans (hE5 n hn)
  have hS7 : S7.card ≤ K7 := hK7 n hn (two_mul_card_S7_le hn)
  have hS1 : S1.card ≤ K1 := hK1 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2
