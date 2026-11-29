import Mathlib

/-!
# OEIS A241870: Number of compositions of n whose smallest part has multiplicity k

Source: https://oeis.org/A241870
Credit: @nijv

Claim (Vaclav Kotesovec's conjecture on A241870 / A238342): for every integer k > 0, the number
a(k, n) of compositions of n in which the smallest part appears with multiplicity exactly k
(with A241870 being column k = 10) satisfies
a(k, n) ~ n^k * ((1 + sqrt 5) / 2)^(n - 2*k - 1) / (5^((k + 1) / 2) * k!) as n tends to infinity.
Conventions: a composition of n is a list of positive integers summing to n (length ≤ n).
For a nonempty list l, its smallest part is l.foldl min l.head; we encode the condition directly
as ∃ m ≥ 1, (∀ x ∈ l, m ≤ x) ∧ l.count m = k.
-/

namespace OMA.S_oeis_a241870

/-- Number of compositions of n (lists of positive integers summing to n) whose minimum part has
multiplicity exactly k. -/
noncomputable def a (k n : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧
    ∃ m : ℕ, 0 < m ∧ (∀ x ∈ l, m ≤ x) ∧ l.count m = k}

theorem main : ∀ k : ℕ, 0 < k →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a k n : ℝ))
      (fun n : ℕ =>
        (n : ℝ) ^ k * ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) - 2 * (k : ℝ) - 1) /
          ((5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (k.factorial : ℝ))) := by
  sorry

end OMA.S_oeis_a241870
