import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R2 of step Erdos1052.erdos_1052.R4.H1.R3.H2
-- Credit: @joffewilliam

/-!
# Exact 3-Adic Conservation and Three-Source Valuation Decomposition

Reduces `Erdos1052.erdos_1052.R4.H1.R3.H2` (`∃ E, ∀ n, IsUnitaryPerfect n → padicValNat 3 n ≤ E`)
by proving unconditionally the exact 3-adic conservation identity for every unitary perfect `n`:

1. **Unitary divisor product identity**: via `OMA.R_Erdos1052_erdos_1052_R4.balance_eq`,
   `0 < n`, `2 ∣ n`, and `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
2. **Complete vanishing outside `p ≡ 2 (mod 3)` with odd exponent**:
   - For `p = 3` (`e ≥ 1`), `3 ∤ 1 + 3 ^ e`, so `(1 + 3 ^ e).factorization 3 = 0`.
   - For `p % 3 = 1`, `3 ∤ 1 + p ^ e`, so `(1 + p ^ e).factorization 3 = 0`.
   - For `Even e`, `3 ∤ 1 + p ^ e`, so `(1 + p ^ e).factorization 3 = 0`.
   In particular `(1 + 2 ^ a).factorization 3 = 0` whenever `Even a`.
3. **Exact three-source 3-adic valuation identity**:
   `padicValNat 3 n = (1 + 2 ^ n.factorization 2).factorization 3 + ∑_{p ∈ S₂} (1 + p).factorization 3 + ∑_{p ∈ R₂} (1 + p ^ n.factorization p).factorization 3`,
   where `S₂` consists of simple odd primes `p ≡ 2 (mod 3)` and `R₂` consists of repeated odd
   primes `p ≡ 2 (mod 3)` with odd exponent `e ≥ 3` (which additionally satisfy `1 + p ∣ 1 + p ^ e`).

This splits the uniform bound on `padicValNat 3 n` cleanly into its three disjoint additive sources:
- `H1`: uniform bound on the odd-exponent seed contribution `(1 + 2 ^ v_2(n)).factorization 3`;
- `H2`: uniform bound on the simple `2 (mod 3)` prime supply `∑_{p ∈ S₂} (1 + p).factorization 3`;
- `H3`: uniform bound on the repeated odd-exponent `2 (mod 3)` supply `∑_{p ∈ R₂} (1 + p ^ e).factorization 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2

open Finset
open scoped BigOperators

/-- Uniform bound on the 3-adic valuation contributed by the seed `1 + 2 ^ a` when `a = v_2(n)`
is odd. -/
def H1 : Prop :=
  ∃ E₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Odd (n.factorization 2) → (1 + 2 ^ n.factorization 2).factorization 3 ≤ E₁

/-- Uniform bound on the total 3-adic valuation contributed by simple odd primes `p ≡ 2 (mod 3)`
dividing `n`. -/
def H2 : Prop :=
  ∃ E₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2),
      (1 + p).factorization 3 ≤ E₂

/-- Uniform bound on the total 3-adic valuation contributed by repeated odd primes `p ≡ 2 (mod 3)`
with odd exponent `3 ≤ v_p(n)` (carrying `1 + p ∣ 1 + p ^ v_p(n)`). -/
def H3 : Prop :=
  ∃ E₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
          1 + p ∣ 1 + p ^ n.factorization p),
      (1 + p ^ n.factorization p).factorization 3 ≤ E₃

lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hpos := hn.2
  by_contra h2
  have hnot2 : 2 ∉ n.primeFactors := fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)
  have hcard : n.primeFactors.card ≤ 1 := by
    have hfac := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2, add_zero] at hfac
    have hle : ∑ _p ∈ n.primeFactors, 1 ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun he => hnot2 (he ▸ hp)
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa [hfac] using hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hpe : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have hself := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hpos.ne'
      rw [hpe, Finset.prod_empty] at hself
      exact hself.symm
    rw [hpe, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpe : p ^ n.factorization p = n := by
      have hself := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hpos.ne'
      rw [hp, Finset.prod_singleton] at hself
      exact hself
    rw [hp, Finset.prod_singleton] at hprod
    rw [hpe] at hprod
    have hge2 : 2 ≤ n := by
      have hpm : p ∈ n.primeFactors := by rw [hp]; simp
      have := (Nat.prime_of_mem_primeFactors hpm).two_le
      have := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hpm)
      omega
    omega

lemma not_three_dvd_one_add_pow_of_even {p e : ℕ} (he : Even e) :
    ¬ 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hmod : p ^ 2 % 3 = 0 ∨ p ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h]; norm_num)
  have hpow : ∀ m : ℕ, p ^ (2 * m) % 3 = 0 ∨ p ^ (2 * m) % 3 = 1 := by
    intro m
    rw [pow_mul]
    induction m with
    | zero => right; simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h1 | h1 <;> rcases hmod with h2 | h2 <;> (rw [h1, h2]; norm_num)
  have hk := hpow k
  rw [show k + k = 2 * k by omega]
  omega

lemma not_three_dvd_one_add_pow_of_mod3_ne_two {p e : ℕ} (he : 1 ≤ e) (hp : p % 3 ≠ 2) :
    ¬ 3 ∣ 1 + p ^ e := by
  have hcases : p % 3 = 0 ∨ p % 3 = 1 := by omega
  rcases hcases with h0 | h1
  · have hdiv : 3 ∣ p ^ e := dvd_pow (Nat.dvd_of_mod_eq_zero h0) (by omega)
    obtain ⟨m, hm⟩ := hdiv
    omega
  · have hmod : ∀ m : ℕ, p ^ m % 3 = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ j ih => rw [pow_succ, Nat.mul_mod, ih, h1]
    have := hmod e
    omega

lemma one_add_dvd_one_add_pow_of_odd {p e : ℕ} (he : Odd e) :
    1 + p ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  cases p with
  | zero => simp
  | succ t =>
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep : 1 + (t + 1) ^ (2 * (j + 1) + 1) =
          (1 + (t + 1) ^ (2 * j + 1)) + (1 + (t + 1)) * ((t + 1) ^ (2 * j + 1) * t) := by ring
      rw [hstep]
      exact dvd_add ih (dvd_mul_right _ _)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H2 := by
  rintro ⟨E1, hE1⟩ ⟨E2, hE2⟩ ⟨E3, hE3⟩
  refine ⟨E1 + E2 + E3, fun n hn => ?_⟩
  have hpos := hn.2
  have hpad : padicValNat 3 n = n.factorization 3 :=
    (Nat.factorization_def n Nat.prime_three).symm
  rw [hpad]
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hfac
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hpos.ne'⟩
  have hsplit : n.factorization 3 =
      (1 + 2 ^ n.factorization 2).factorization 3 +
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 := by
    rw [Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 3) h2mem, hfac]
  set S2 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)
  set R2 := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p)
  have hdisj : Disjoint S2 R2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.2.1
    have h2 := (Finset.mem_filter.mp hp2).2.2.1
    omega
  have hsub : S2 ∪ R2 ⊆ n.primeFactors.erase 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).1⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).1⟩
  have hzero : ∀ p ∈ n.primeFactors.erase 2, p ∉ S2 ∪ R2 →
      (1 + p ^ n.factorization p).factorization 3 = 0 := by
    intro p hp hnot
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpe1 : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm))
    by_cases hmod : p % 3 = 2
    · by_cases hodd : Odd (n.factorization p)
      · exfalso
        rcases eq_or_lt_of_le hpe1 with he1 | he2
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpm, hp2, he1.symm, hmod⟩))
        · have he3 : 3 ≤ n.factorization p := by
            obtain ⟨k, hk⟩ := hodd
            omega
          exact hnot (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpm, hp2, he3, hodd, hmod, one_add_dvd_one_add_pow_of_odd hodd⟩))
      · exact Nat.factorization_eq_zero_of_not_dvd
          (not_three_dvd_one_add_pow_of_even (Nat.not_odd_iff_even.mp hodd))
    · exact Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_one_add_pow_of_mod3_ne_two hpe1 hmod)
  have hsum_eq :
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ S2, (1 + p).factorization 3 +
      ∑ p ∈ R2, (1 + p ^ n.factorization p).factorization 3 := by
    rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2.1, pow_one]
  have hseed : (1 + 2 ^ n.factorization 2).factorization 3 ≤ E1 := by
    by_cases ha : Odd (n.factorization 2)
    · exact hE1 n hn ha
    · rw [Nat.factorization_eq_zero_of_not_dvd
        (not_three_dvd_one_add_pow_of_even (Nat.not_odd_iff_even.mp ha))]
      exact Nat.zero_le _
  have hS2 : ∑ p ∈ S2, (1 + p).factorization 3 ≤ E2 := hE2 n hn
  have hR2 : ∑ p ∈ R2, (1 + p ^ n.factorization p).factorization 3 ≤ E3 := hE3 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2
