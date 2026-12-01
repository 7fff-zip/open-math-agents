import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
For a unitary perfect number n, the unitary divisor sum is the product of (1 + p^e) over p^e || n
and equals 2n (lemmas of the merged reduction Erdos1052.erdos_1052.R2), so the product of
(1 + p^-e) is 2n/n = 2. For the odd primes with exponent at least 2, each factor is at most
1 + 1/q^2, and for any finite set of odd numbers q >= 3 all at most M the product of (1 + 1/q^2)
is at most (4/3)(2M+1)/(2M+2): induct on the largest element y, using
(y^2+1)(2y-3)(2y+2) + (2y+6) = (2y+1) y^2 (2y-2).
-/

namespace OMA.UnitaryAbundancyH3

theorem step_ineq (b : ℕ) :
    (1 + 1 / ((b + 2 : ℕ) : ℚ) ^ 2) * ((4 / 3 : ℚ) * ((2 * (b : ℚ) + 1) / (2 * (b : ℚ) + 2))) ≤
      (4 / 3 : ℚ) * ((2 * ((b + 2 : ℕ) : ℚ) + 1) / (2 * ((b + 2 : ℕ) : ℚ) + 2)) := by
  push_cast
  have hb : (0 : ℚ) ≤ b := by positivity
  have key : (4 / 3 : ℚ) * ((2 * (b + 2) + 1) / (2 * (b + 2) + 2)) -
      (1 + 1 / ((b : ℚ) + 2) ^ 2) * (4 / 3 * ((2 * b + 1) / (2 * b + 2))) =
      (4 / 3) * (2 * b + 10) / ((2 * b + 6) * (2 * b + 2) * (b + 2) ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg, key]
  positivity

/-- Telescoping bound: a finite set of odd numbers at least 3, all at most M. -/
theorem odd_prod_bound (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ 3 ≤ q) :
    ∀ M : ℕ, 1 ≤ M → (∀ q ∈ S, q ≤ M) →
      ∏ q ∈ S, (1 + 1 / (q : ℚ) ^ 2) ≤ (4 / 3 : ℚ) * ((2 * (M : ℚ) + 1) / (2 * (M : ℚ) + 2)) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro M hM _
    rw [Finset.prod_empty]
    have hM' : (1 : ℚ) ≤ M := by exact_mod_cast hM
    rw [← sub_nonneg]
    have key : (4 / 3 : ℚ) * ((2 * (M : ℚ) + 1) / (2 * (M : ℚ) + 2)) - 1 =
        (2 * M - 2) / (3 * (2 * M + 2)) := by
      field_simp
      ring
    rw [key]
    apply div_nonneg <;> linarith
  | insert a s ha ih =>
    intro M hM hle
    have haS : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.prod_insert haS]
    obtain ⟨hao, ha3⟩ := hS a (Finset.mem_insert_self a s)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have hb1 : 1 ≤ b := by
      rcases hao with ⟨k, hk⟩
      omega
    have hs' : ∀ q ∈ s, Odd q ∧ 3 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hsb : ∀ q ∈ s, q ≤ b := by
      intro q hq
      have h1 := ha q hq
      obtain ⟨hqo, -⟩ := hs' q hq
      rcases hqo with ⟨k, hk⟩
      rcases hao with ⟨j, hj⟩
      omega
    have IH := ih hs' b hb1 hsb
    have hf : (0 : ℚ) ≤ 1 + 1 / ((b + 2 : ℕ) : ℚ) ^ 2 := by positivity
    have hM2 : b + 2 ≤ M := hle (b + 2) (Finset.mem_insert_self _ s)
    calc (1 + 1 / ((b + 2 : ℕ) : ℚ) ^ 2) * ∏ q ∈ s, (1 + 1 / (q : ℚ) ^ 2)
        ≤ (1 + 1 / ((b + 2 : ℕ) : ℚ) ^ 2) *
            ((4 / 3 : ℚ) * ((2 * (b : ℚ) + 1) / (2 * (b : ℚ) + 2))) :=
          mul_le_mul_of_nonneg_left IH hf
      _ ≤ (4 / 3 : ℚ) * ((2 * ((b + 2 : ℕ) : ℚ) + 1) / (2 * ((b + 2 : ℕ) : ℚ) + 2)) :=
          step_ineq b
      _ ≤ (4 / 3 : ℚ) * ((2 * (M : ℚ) + 1) / (2 * (M : ℚ) + 2)) := by
          have hM' : ((b + 2 : ℕ) : ℚ) ≤ M := by exact_mod_cast hM2
          have h0 : (0 : ℚ) ≤ ((b + 2 : ℕ) : ℚ) := by positivity
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

end OMA.UnitaryAbundancyH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact hsum
  have hpow := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  constructor
  · have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    rw [Finset.prod_congr rfl (fun (p : ℕ) hp => show (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p by
      rw [eq_div_iff (hne p hp), add_mul, inv_mul_cancel₀ (hne p hp), one_mul, add_comm])]
    rw [Finset.prod_div_distrib]
    have h1 : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
      exact_mod_cast hprod
    have h2 : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
      exact_mod_cast hpow
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    rw [h1, h2, mul_div_assoc, div_self hnq, mul_one]
  · have hS : ∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
        Odd q ∧ 3 ≤ q := by
      intro q hq
      obtain ⟨hqf, h2, -⟩ := Finset.mem_filter.mp hq
      have hp := Nat.prime_of_mem_primeFactors hqf
      exact ⟨hp.odd_of_ne_two h2, by have := hp.two_le; omega⟩
    have hle : ∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q), q ≤ n := by
      intro q hq
      obtain ⟨hqf, -, -⟩ := Finset.mem_filter.mp hq
      exact Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hqf)
    have hA : ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹) ≤
        ∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
        (1 + 1 / (q : ℚ) ^ 2) := by
      apply Finset.prod_le_prod
      · intro q _
        positivity
      · intro q hq
        obtain ⟨hqf, -, he⟩ := Finset.mem_filter.mp hq
        have hq1 : (1 : ℚ) ≤ q := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hqf).one_lt.le
        have hle2 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q := pow_le_pow_right₀ hq1 he
        have hinv := inv_anti₀ (by positivity) hle2
        rw [one_div]
        linarith
    have hB := OMA.UnitaryAbundancyH3.odd_prod_bound _ hS n (Nat.one_le_iff_ne_zero.mpr hn0) hle
    have hfr : (2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hC : (4 / 3 : ℚ) * ((2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2)) ≤ 4 / 3 := by
      calc (4 / 3 : ℚ) * ((2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2)) ≤ (4 / 3 : ℚ) * 1 :=
            mul_le_mul_of_nonneg_left hfr (by norm_num)
        _ = 4 / 3 := mul_one _
    exact le_trans hA (le_trans hB hC)

