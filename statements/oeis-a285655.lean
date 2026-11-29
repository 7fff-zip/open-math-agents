import Mathlib

/-!
# OEIS A285655: earliest permutation with at least 6 distinct prime factors in adjacent products

Source: https://oeis.org/A285655
Credit: Sudharsan Rajendiran

A285655 is the lexicographically earliest sequence of distinct positive terms such that the product
of two consecutive terms has at least 6 distinct prime factors (offset 1). The entry (Rémy Sigrist,
Apr 2017) conjectures a(n) ~ n.

Conventions: the sequence is indexed from 1; the value at index 0 is irrelevant. Since the sequence
can always be extended by an unused multiple of 30030 (as noted in the entry), the lexicographically
earliest sequence is the greedy one: a(1) = 1 and, for n >= 2, a(n) is the least positive integer not
among a(1), ..., a(n-1) such that a(n-1) * a(n) has at least 6 distinct prime factors. We
characterize a by this greedy rule (it determines a uniquely by induction) and state the claim for
every such a. Distinct prime factors are counted by `Nat.primeFactors`.
-/

namespace OMA.S_oeis_a285655

/-- The greedy characterization of A285655 (indices from 1). -/
def IsA285655 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsLeast {m : ℕ | 0 < m ∧ (∀ k : ℕ, 1 ≤ k → k < n → a k ≠ m) ∧
        6 ≤ (a (n - 1) * m).primeFactors.card} (a n)

theorem main :
    ∀ a : ℕ → ℕ, IsA285655 a →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  sorry

end OMA.S_oeis_a285655
