import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R1 of step Erdos1052.erdos_1052.R4.H1.R4.H2
-- Credit: @joffewilliam

/-!
# 3/5/7-Adic Sieving and Mod-12 Tail Dichotomy for Large Simple Odd Unitary Primes

Reduces `Erdos1052.erdos_1052.R4.H1.R4.H2` (existence of a threshold `M` and uniform bound `B`
on simple odd prime factors `p ≥ M` of unitary perfect numbers carrying the harmonic-product and
3-adic ceilings) by fixing the threshold `M = 13` and proving unconditionally:

1. **5-adic and 7-adic valuation elimination**: via `OMA.R_Erdos1052_erdos_1052_R4.balance_eq`,
   every simple odd prime `p ∥ n` with `p % 5 = 4` satisfies `5 ∣ 1 + p` (bounding their count by
   `n.factorization 5`), and every `p ∥ n` with `p % 7 = 6` satisfies `7 ∣ 1 + p` (bounding their
   count by `n.factorization 7`). Together with the hypothesis's 3-adic bound (`p % 3 = 2`), all
   simple primes with `3 ∣ 1 + p`, `5 ∣ 1 + p`, or `7 ∣ 1 + p` are bounded by
   `n.factorization 3 + n.factorization 5 + n.factorization 7`.
2. **Mod-12 tail dichotomy and prime-divisor floor (`11 ≤ r`)**: every remaining simple prime
   `p ≥ 13` satisfies `p % 3 = 1`, `¬ 5 ∣ 1 + p`, and `¬ 7 ∣ 1 + p`, splitting cleanly into:
   - `p % 12 = 7`: forces `31 ≤ p` (eliminating `p = 19`, since `19 % 5 = 4`), `2 ≤ (1 + p).factorization 2`,
     and `2 * card ≤ n.factorization 2 + 1` (via `simple_odd_mod4_two_adic_bound`);
   - `p % 12 = 1`: forces `37 ≤ p` (eliminating `p = 13`, since `13 % 7 = 6`, and `25`), exact
     2-adic valuation `(1 + p).factorization 2 = 1`, and every odd prime divisor `r ∣ 1 + p`
     satisfies `11 ≤ r`.

This splits `Erdos1052.erdos_1052.R4.H1.R4.H2` into three arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 3 + n.factorization 5 + n.factorization 7`;
- `H2`: uniform bound on the sieved `p % 12 = 7` tail (`31 ≤ p`, `2 * card ≤ v_2(n) + 1`);
- `H3`: uniform bound on the sieved `p % 12 = 1` tail (`37 ≤ p`, `v_2(1 + p) = 1`, `∀ r ∣ 1 + p`, `r ≥ 11`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R1

open Finset
open scoped BigOperators Classical

/-- Uniform bound on `v_3(n) + v_5(n) + v_7(n)` for unitary perfect numbers (paying for all simple
odd primes `p` with `3 ∣ 1 + p`, `5 ∣ 1 + p`, or `7 ∣ 1 + p`). -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 + n.factorization 5 + n.factorization 7 ≤ E

/-- Uniform bound on sieved simple odd primes `p ≡ 7 (mod 12)` (`31 ≤ p`, `¬ 5 ∣ 1 + p`,
`¬ 7 ∣ 1 + p`, `2 ≤ v_2(1 + p)`, `2 * card ≤ v_2(n) + 1`) carrying the harmonic-product ceilings. -/
def H2 : Prop :=
  ∃ B₇ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 : ℚ) / (p : ℚ)) < 1 →
    let S7 := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 31 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ ¬ 7 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    2 * S7.card ≤ n.factorization 2 + 1 → S7.card ≤ B₇

/-- Uniform bound on sieved simple odd primes `p ≡ 1 (mod 12)` (`37 ≤ p`, `v_2(1 + p) = 1`,
every odd prime divisor `r ∣ 1 + p` satisfies `11 ≤ r`) carrying the harmonic-product ceilings. -/
def H3 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter
      (fun p => p % 12 = 1 ∧ 37 ≤ p ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p → 11 ≤ r)).card ≤ B₁

lemma q_adic_simple_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)).card ≤
      n.factorization q := by
  set T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization q) hprod
  have hqndvd2 : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hqndvd2, zero_add] at hfac
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization q := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, he1, hdvd⟩ := Finset.mem_filter.mp hp
      rw [he1, pow_one]
      exact (hq.dvd_iff_one_le_factorization (by positivity)).mp hdvd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization q := hfac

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H2 := by
  rintro ⟨E, hE⟩ ⟨B7, hB7⟩ ⟨B1, hB1⟩
  refine ⟨13, E + B7 + B1, fun n hn hprod hsum h3 => ?_⟩
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 13 ≤ p)
  set T3 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)
  set T5 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 5 ∣ 1 + p)
  set T7 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 7 ∣ 1 + p)
  set S7 := n.primeFactors.filter
    (fun p => p % 12 = 7 ∧ 31 ≤ p ∧ n.factorization p = 1 ∧
      ¬ 5 ∣ 1 + p ∧ ¬ 7 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
  set S1 := n.primeFactors.filter
    (fun p => p % 12 = 1 ∧ 37 ≤ p ∧ n.factorization p = 1 ∧
      (1 + p).factorization 2 = 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p → 11 ≤ r)
  have hS7_cap : 2 * S7.card ≤ n.factorization 2 + 1 := by
    have hsw := OMA.R_Erdos1052_erdos_1052_R4_H1_R4.simple_odd_mod4_two_adic_bound hn
    have hsub1 : S7 ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
      intro p hp
      obtain ⟨hpm, hm12, hp31, he1, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpm, by omega, he1⟩
    have hsub2 : S7 ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3) := by
      intro p hp
      obtain ⟨hpm, hm12, hp31, he1, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpm, by omega, he1, by omega⟩
    have c1 := Finset.card_le_card hsub1
    have c2 := Finset.card_le_card hsub2
    omega
  have hsub : S ⊆ T3 ∪ T5 ∪ T7 ∪ S7 ∪ S1 := by
    intro p hp
    obtain ⟨hpm, hp2, he1, hp13⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    simp only [Finset.mem_union]
    by_cases hmod3 : p % 3 = 2
    · left; left; left; left
      exact Finset.mem_filter.mpr ⟨hpm, hp2, he1, hmod3⟩
    · by_cases h5 : 5 ∣ 1 + p
      · left; left; left; right
        exact Finset.mem_filter.mpr ⟨hpm, he1, h5⟩
      · by_cases h7 : 7 ∣ 1 + p
        · left; left; right
          exact Finset.mem_filter.mpr ⟨hpm, he1, h7⟩
        · have hmod3_ne0 : p % 3 ≠ 0 := by
            intro h0
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hpodd : p % 2 = 1 := by
            obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
            omega
          have hmod12 : p % 12 = 1 ∨ p % 12 = 7 := by omega
          rcases hmod12 with h1 | h7m
          · right
            have hp37 : 37 ≤ p := by
              by_contra hlt
              have hcases : p = 13 ∨ p = 25 := by omega
              rcases hcases with rfl | rfl
              · exact h7 (by decide)
              · exact (by decide : ¬ Nat.Prime 25) hpp
            have hnot3 : ¬ 3 ∣ 1 + p := by omega
            have hge11 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p → 11 ≤ r := by
              intro r hr hr2 hrdvd
              by_contra hlt
              have hrge2 := hr.two_le
              obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
              have hrcases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 := by omega
              rcases hrcases with rfl | rfl | rfl | rfl
              · exact hnot3 hrdvd
              · exact h5 hrdvd
              · exact h7 hrdvd
              · exact (by decide : ¬ Nat.Prime 9) hr
            exact Finset.mem_filter.mpr ⟨hpm, h1, hp37, he1,
              v2_one_add_eq_one_of_mod4_one (by omega), hge11⟩
          · left; right
            have hp31 : 31 ≤ p := by
              by_contra hlt
              have h19 : p = 19 := by omega
              subst h19
              exact h5 (by decide)
            exact Finset.mem_filter.mpr ⟨hpm, h7m, hp31, he1, h5, h7,
              two_le_v2_one_add_of_mod4_three (by omega)⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (T3 ∪ T5 ∪ T7 ∪ S7) S1
  have hc3 := Finset.card_union_le (T3 ∪ T5 ∪ T7) S7
  have hc4 := Finset.card_union_le (T3 ∪ T5) T7
  have hc5 := Finset.card_union_le T3 T5
  have hT5 : T5.card ≤ n.factorization 5 := q_adic_simple_bound hn (by decide) (by decide)
  have hT7 : T7.card ≤ n.factorization 7 := q_adic_simple_bound hn (by decide) (by decide)
  have hEv := hE n hn
  have hS7b : S7.card ≤ B7 := hB7 n hn hprod hsum hS7_cap
  have hS1b : S1.card ≤ B1 := hB1 n hn hprod hsum
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R1
