import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R4.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Simultaneous 3-Adic and 5-Adic Valuation Elimination and 121-Power Threshold for Repeated Primes

Reduces `Erdos1052.erdos_1052.R4.H2.R2.H2` (uniform bound on the repeated odd prime set
`R2(n) = {p ∈ n.primeFactors | p ≠ 2 ∧ 2 ≤ v_p(n)}` carrying the rational reciprocal-sum deficit
bound `∑_{p ∈ R2} 1 / p^{v_p(n)} ≤ (2^a - 1) / (2^a + 1)`) by establishing unconditionally:

1. **Graham 3-adic elimination (`p ≡ 2 (mod 3)`, `Odd v_p(n)`)**: every such prime satisfies
   `3 ∣ 1 + p ^ v_p(n)`, contributing at least `1` to `n.factorization 3` via
   `OMA.R_Erdos1052_erdos_1052_R4.balance_eq`. Their count is bounded unconditionally by
   `n.factorization 3`.
2. **5-adic elimination (`p ≡ 2, 3 (mod 5)`, `v_p(n) % 4 = 2`)**: every such prime satisfies
   `5 ∣ 1 + p ^ v_p(n)`, contributing at least `1` to `n.factorization 5`. Their count is bounded
   unconditionally by `n.factorization 5`.
3. **13x sharper repeated-power lower bound (`121 ≤ p ^ v_p(n)`) and 3-adic exclusion**: outside
   `{3, 5}` and the two valuation-bounded classes above, EVERY remaining repeated odd prime
   `p ∈ R2_hi` satisfies:
   - `7 ≤ p`, `2 ≤ v_p(n)`, and `¬ 3 ∣ 1 + p ^ v_p(n)`;
   - `121 ≤ p ^ v_p(n)` (specifically `7^4 = 2401` when `4 ∣ e`, `11^2 = 121` when `e % 4 = 2`
     with `p % 5 ∈ {1, 4}`, and `7^3 = 343` when `Odd e` with `p % 3 = 1`);
   - `(1 + p ^ v_p(n)) % 8 = 2 ∧ ¬ 5 ∣ 1 + p ^ v_p(n)` whenever `Even (v_p(n))`;
   - preservation of both `R2_hi.card ≤ a + 1` and the rational reciprocal-sum deficit bound
     `∑_{p ∈ R2_hi} 1 / p^{v_p(n)} ≤ (2^a - 1) / (2^a + 1)`.

This splits `Erdos1052.erdos_1052.R4.H2.R2.H2` cleanly into three arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 3`;
- `H2`: uniform bound on `n.factorization 5`;
- `H3`: uniform bound on the high-power 3-adic-free subset `R2_hi` (`121 ≤ p ^ e`) carrying the
  rational reciprocal-sum deficit bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the 3-adic valuation of a unitary perfect number (paying for all odd-exponent
repeated primes `p ≡ 2 (mod 3)`). -/
def H1 : Prop :=
  ∃ E₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 ≤ E₃

/-- Uniform bound on the 5-adic valuation of a unitary perfect number (paying for all `e % 4 = 2`
repeated primes `p ≡ 2, 3 (mod 5)`). -/
def H2 : Prop :=
  ∃ E₅ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 5 ≤ E₅

/-- Uniform bound on high-power 3-adic-free repeated odd prime factors (`7 ≤ p`, `121 ≤ p ^ e`,
`¬ 3 ∣ 1 + p ^ e`) carrying the 2-adic cardinality cap and rational reciprocal-sum deficit bound. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let Rhi := n.primeFactors.filter
      (fun p => 7 ≤ p ∧ 2 ≤ n.factorization p ∧ 121 ≤ p ^ n.factorization p ∧
        ¬ 3 ∣ 1 + p ^ n.factorization p ∧
        (Even (n.factorization p) →
          (1 + p ^ n.factorization p) % 8 = 2 ∧ ¬ 5 ∣ 1 + p ^ n.factorization p))
    1 ≤ a → Rhi.card ≤ a + 1 →
    ∑ p ∈ Rhi, (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) ≤
      ((2 : ℚ) ^ a - 1) / ((2 : ℚ) ^ a + 1) →
    Rhi.card ≤ K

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

lemma not_three_dvd_one_add_even_pow {q e : ℕ} (he : Even e) :
    ¬ 3 ∣ 1 + q ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hsq : q ^ 2 % 3 = 0 ∨ q ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h]; norm_num)
  have hpow : ∀ k : ℕ, q ^ (2 * k) % 3 = 0 ∨ q ^ (2 * k) % 3 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => right; simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h1 | h1 <;> rcases hsq with h2 | h2 <;> (rw [h1, h2]; norm_num)
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma not_three_dvd_one_add_mod3_one {q e : ℕ} (hq : q % 3 = 1) :
    ¬ 3 ∣ 1 + q ^ e := by
  have hpow : ∀ k : ℕ, q ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hq]
  have := hpow e
  omega

lemma three_dvd_one_add_mod3_two_odd {q e : ℕ} (hq : q % 3 = 2) (he : Odd e) :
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
        (three_dvd_one_add_mod3_two_odd hmod hodd)
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization 3 := hfac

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H2 := by
  rintro ⟨E3, hE3⟩ ⟨E5, hE5⟩ ⟨K, hK⟩
  refine ⟨2 + E3 + E5 + K, fun n hn ha1 hcard _ hsum => ?_⟩
  set R2 := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  set T3 := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  set T5 := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ n.factorization q % 4 = 2 ∧ (q % 5 = 2 ∨ q % 5 = 3))
  set Rhi := n.primeFactors.filter
    (fun p => 7 ≤ p ∧ 2 ≤ n.factorization p ∧ 121 ≤ p ^ n.factorization p ∧
      ¬ 3 ∣ 1 + p ^ n.factorization p ∧
      (Even (n.factorization p) →
        (1 + p ^ n.factorization p) % 8 = 2 ∧ ¬ 5 ∣ 1 + p ^ n.factorization p))
  have hRhi_sub : Rhi ⊆ R2 := by
    intro p hp
    obtain ⟨hpm, hp7, he2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpm, by omega, he2⟩
  have hRhi_card : Rhi.card ≤ n.factorization 2 + 1 :=
    (Finset.card_le_card hRhi_sub).trans hcard
  have hRhi_sum : ∑ p ∈ Rhi, (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) ≤
      ((2 : ℚ) ^ n.factorization 2 - 1) / ((2 : ℚ) ^ n.factorization 2 + 1) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hRhi_sub
      (fun p _ _ => by positivity : ∀ p ∈ R2, p ∉ Rhi → (0 : ℚ) ≤ 1 / ((p ^ n.factorization p : ℕ) : ℚ))
    exact hle.trans hsum
  have h5p : Nat.Prime 5 := by decide
  have hsub : R2 ⊆ ({3, 5} : Finset ℕ) ∪ T3 ∪ T5 ∪ Rhi := by
    intro p hp
    obtain ⟨hpm, hp2, he2⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpge2 := hpp.two_le
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    by_cases hp3 : p = 3
    · left; left; left; left; exact hp3
    · by_cases hp5 : p = 5
      · left; left; left; right; exact hp5
      · have hpodd : Odd p := hpp.odd_of_ne_two hp2
        have hp7 : 7 ≤ p := by
          obtain ⟨k, hk⟩ := hpodd
          omega
        have hmod3_ne0 : p % 3 ≠ 0 := by
          intro h0
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        have hmod5_ne0 : p % 5 ≠ 0 := by
          intro h0
          exact hp5 ((Nat.prime_dvd_prime_iff_eq h5p hpp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        by_cases hev : Even (n.factorization p)
        · have he4 : 4 ∣ n.factorization p ∨ n.factorization p % 4 = 2 := by
            obtain ⟨k, hk⟩ := hev
            omega
          rcases he4 with hd4 | hm4
          · right
            have hege4 : 4 ≤ n.factorization p := by
              obtain ⟨k, hk⟩ := hd4
              omega
            have h121 : 121 ≤ p ^ n.factorization p := by
              calc
                121 ≤ 7 ^ 4 := by decide
                _ ≤ p ^ 4 := Nat.pow_le_pow_left hp7 4
                _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hege4
            exact Finset.mem_filter.mpr ⟨hpm, hp7, he2, h121, not_three_dvd_one_add_even_pow hev,
              fun _ => ⟨one_add_even_pow_mod_eight hpodd hev,
                not_five_dvd_one_add_of_four_dvd hmod5_ne0 hd4⟩⟩
          · have hmod5 : (p % 5 = 2 ∨ p % 5 = 3) ∨ (p % 5 = 1 ∨ p % 5 = 4) := by omega
            rcases hmod5 with h23 | h14
            · left; right
              exact Finset.mem_filter.mpr ⟨hpm, hp2, hm4, h23⟩
            · right
              have hp11 : 11 ≤ p := by
                obtain ⟨k, hk⟩ := hpodd
                by_contra hlt
                have hp9 : p = 9 := by omega
                subst hp9
                exact (by decide : ¬ Nat.Prime 9) hpp
              have h121 : 121 ≤ p ^ n.factorization p := by
                calc
                  121 = 11 ^ 2 := by decide
                  _ ≤ p ^ 2 := Nat.pow_le_pow_left hp11 2
                  _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he2
              exact Finset.mem_filter.mpr ⟨hpm, hp7, he2, h121, not_three_dvd_one_add_even_pow hev,
                fun _ => ⟨one_add_even_pow_mod_eight hpodd hev,
                  not_five_dvd_one_add_of_mod5_one_or_four h14 hev⟩⟩
        · have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hev
          by_cases hmod3_2 : p % 3 = 2
          · left; left; right
            exact Finset.mem_filter.mpr ⟨hpm, hmod3_2, hodd⟩
          · right
            have hmod3_1 : p % 3 = 1 := by omega
            have he3 : 3 ≤ n.factorization p := by
              obtain ⟨k, hk⟩ := hodd
              omega
            have h121 : 121 ≤ p ^ n.factorization p := by
              calc
                121 ≤ 7 ^ 3 := by decide
                _ ≤ p ^ 3 := Nat.pow_le_pow_left hp7 3
                _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he3
            exact Finset.mem_filter.mpr ⟨hpm, hp7, he2, h121, not_three_dvd_one_add_mod3_one hmod3_1,
              fun hev' => absurd hev' hev⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (({3, 5} : Finset ℕ) ∪ T3 ∪ T5) Rhi
  have hc3 := Finset.card_union_le (({3, 5} : Finset ℕ) ∪ T3) T5
  have hc4 := Finset.card_union_le ({3, 5} : Finset ℕ) T3
  have h35 : ({3, 5} : Finset ℕ).card = 2 := by decide
  have hT3 : T3.card ≤ E3 := (three_adic_bound hn).trans (hE3 n hn)
  have hT5 : T5.card ≤ E5 := (five_adic_bound hn).trans (hE5 n hn)
  have hRhi : Rhi.card ≤ K := hK n hn ha1 hRhi_card hRhi_sum
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1
