import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2603_17983

/-- The symmetric random-walk recurrence, with n + 1 used for positive indices. -/
def HasRecurrence (c : ℕ → ℝ) (P : ℕ → Polynomial ℝ) : Prop :=
  P 0 = 1 ∧ P 1 = Polynomial.X ∧
    ∀ n : ℕ, Polynomial.X * P (n + 1) =
      Polynomial.C (1 - c (n + 1)) * P (n + 2) + Polynomial.C (c (n + 1)) * P n

/-- Every product expands in the polynomial sequence with nonnegative coefficients. -/
def NonnegativeLinearization (P : ℕ → Polynomial ℝ) : Prop :=
  ∀ m n : ℕ, ∃ g : Fin (m + n + 1) → ℝ,
    (∀ k, 0 ≤ g k) ∧ P m * P n = ∑ k, Polynomial.C (g k) * P k.val

/-- One parity assignment of the recurrence weights; the other is its complement. -/
noncomputable def weight (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Odd n then 1 - s n else s n

/-- Theorem 2.1 of https://arxiv.org/abs/2603.17983. -/
theorem main :
    ∀ s : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < s n ∧ s n < 1) →
      s 2 < 1 - s 1 / (1 - s 1) →
      (∀ n : ℕ, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) →
      ∃ P Q : ℕ → Polynomial ℝ,
        HasRecurrence (weight s) P ∧ HasRecurrence (fun n => 1 - weight s n) Q ∧
        NonnegativeLinearization P ∧ NonnegativeLinearization Q := by
  sorry

end OMA.S_arxiv_2603_17983
