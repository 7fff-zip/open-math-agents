import Mathlib

/-!
# OEIS A259762: smallest k_1 realizing every ordering of pairwise products

Source: https://oeis.org/A259762

Credit: @max-otc

Claim: a(n) is the smallest k_1 such that there are positive integers k_1 > ... > k_n with k_j * k_n > k_(j+1)^2 for j=1..n-1. Conjecture: every ordering of the products x_i*x_j (i <= j) that real numbers x_1 > ... > x_n > 0 can realize (A237749) is also realized by positive integers with k_1 = a(n).
Conventions: offset 1, indices 1..n. An ordering counts as realizable by reals only when all products x_i*x_j (i <= j) are pairwise distinct, i.e. strict orderings. The integer sequence must induce exactly the same strict comparisons.
Not stated here: the part saying the ordering cannot be obtained with k_1 < a(n), and the limit a(n)/2^(n-1) -> 1, which is only an 'it appears' remark.
-/

namespace OMA.S_oeis_a259762

/-- A259762: least `m` such that there are positive integers `k 1 > ... > k n`, `k 1 = m`,
with `k j * k n > k (j+1)^2` for `1 ≤ j < n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ k : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ n → 0 < k i) ∧
    (∀ i, 1 ≤ i → i < n → k (i + 1) < k i) ∧ k 1 = m ∧
    ∀ j, 1 ≤ j → j < n → k (j + 1) ^ 2 < k j * k n}

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ → ℝ,
    (∀ i, 1 ≤ i → i ≤ n → 0 < x i) →
    (∀ i, 1 ≤ i → i < n → x (i + 1) < x i) →
    (∀ i j p q, 1 ≤ i → i ≤ j → j ≤ n → 1 ≤ p → p ≤ q → q ≤ n →
      x i * x j = x p * x q → i = p ∧ j = q) →
    ∃ m : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ n → 0 < m i) ∧
      (∀ i, 1 ≤ i → i < n → m (i + 1) < m i) ∧ m 1 = a n ∧
      ∀ i j p q, 1 ≤ i → i ≤ j → j ≤ n → 1 ≤ p → p ≤ q → q ≤ n →
        (x i * x j < x p * x q ↔ ((m i : ℝ) * m j < (m p : ℝ) * m q)) := by
  sorry

end OMA.S_oeis_a259762
