import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Erdős 396, step `R1.H2.R2.H2.R1.H2.R4.H2`: Legendre's formula for the small-prime clause

The step asks for `n ≥ k + 1` meeting three clauses. In the first, for every prime `p ≤ k + 1`,
the valuation `v_p((k + 1)!) + v_p(C(n, k + 1))` must be at most the Kummer carry count of `n`
in base `p` (the number of `j ≥ 1` with `p ^ j ≤ 2 (n mod p ^ j)`).

* `H1` (a lemma, proved below as `h1_holds`): Legendre's formula for the falling factorial.
  For a prime `p` and `m ≤ n`, `v_p(m!) + v_p(C(n, m)) = v_p(n (n - 1) ⋯ (n - m + 1))` equals
  `∑_{1 ≤ j ≤ log_p n} (⌊n / p ^ j⌋ - ⌊(n - m) / p ^ j⌋)`, the total number of multiples of
  `p, p ^ 2, …` in the window `(n - m, n]`. Proof: `(n - m)! · n.descFactorial m = n!`,
  `n.descFactorial m = m! · C(n, m)`, and Legendre's theorem for `n!` and `(n - m)!`.
* `H2` (the remaining core): the step with its small-prime clause written in that explicit
  form: for every prime `p ≤ k + 1`, the window count for `(n - k - 1, n]` is at most the carry
  count of `n`. The other two clauses are unchanged.

Given `H1` (with `m = k + 1 ≤ n`), `H2` is equivalent to the step. Both sides of the new
small-prime clause are now digit and floor counts in base `p`, which is the form in which a
choice of `n` (for example, with large base-`p` digits for every small prime) can be checked.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3

/-- Legendre's formula for `v_p(m!) + v_p(C(n, m)) = v_p(n.descFactorial m)`. -/
def H1 : Prop :=
  ∀ p n m : ℕ, p.Prime → m ≤ n →
    (Nat.factorial m).factorization p + (Nat.choose n m).factorization p =
      ∑ j ∈ Finset.Icc 1 (Nat.log p n), (n / p ^ j - (n - m) / p ^ j)

/-- The step with the small-prime clause stated as a Legendre window count. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ j ∈ Finset.Icc 1 (Nat.log p n), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

/-- Legendre's formula for the falling factorial, proved. -/
theorem h1_holds : H1 := by
  intro p n m hp hmn
  have := Fact.mk hp
  have hc : Nat.choose n m ≠ 0 := (Nat.choose_pos hmn).ne'
  have hdesc : (Nat.descFactorial n m).factorization p =
      (Nat.factorial m).factorization p + (Nat.choose n m).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) hc, Finsupp.coe_add, Pi.add_apply]
  have hd0 : Nat.descFactorial n m ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact mul_ne_zero (Nat.factorial_ne_zero _) hc
  have hsplit : (Nat.factorial n).factorization p =
      (Nat.factorial (n - m)).factorization p + (Nat.descFactorial n m).factorization p := by
    rw [← Nat.factorial_mul_descFactorial hmn,
      Nat.factorization_mul (Nat.factorial_ne_zero _) hd0, Finsupp.coe_add, Pi.add_apply]
  have hn : (Nat.factorial n).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (Nat.lt_succ_self _)
  have hnm : (Nat.factorial (n - m)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n - m) / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le n m)))
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_tsub_distrib _
    (fun j _ => Nat.div_le_div_right (Nat.sub_le n m)), ← hn, ← hnm, ← hdesc]
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, hsmall, hmid, hbig⟩ := h2 k hk5
  refine ⟨n, hnk, fun p hp hpk => ?_, hmid, hbig⟩
  rw [h1 p n (k + 1) hp hnk]
  exact hsmall p hp hpk

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3
