import Mathlib

/-!
# OEIS A355885: Smallest odd k with k + 2^m a de Polignac number for m = 1..n

Source: https://oeis.org/A355885
Credit: Sudharsan Rajendiran

A355885(n) is the smallest odd `k` such that `k + 2^m` is a de Polignac number (an odd number not
of the form `p + 2^j` with `p` prime and `j ≥ 0`, A006285) for every `m = 1, ..., n`. The entry
conjectures that this sequence is infinite and bounded, namely `a(n) = K` for all `n ≥ N`.
We state both parts: for every `n ≥ 1` such an odd `k` exists, and `a` is eventually constant.

Conventions: `k` ranges over natural numbers (the terms are positive); `a n` is the infimum of the
set of valid `k`, so it is the least such `k` whenever one exists (the existence part makes this
meaningful). Offset 1.
-/

namespace OMA.S_oeis_a355885

/-- de Polignac numbers (A006285): odd numbers not of the form `p + 2^j`, `p` prime, `j ≥ 0`. -/
def IsDePolignac (n : ℕ) : Prop := Odd n ∧ ¬ ∃ p j : ℕ, p.Prime ∧ n = p + 2 ^ j

/-- `k` is odd and `k + 2^m` is a de Polignac number for all `1 ≤ m ≤ n`. -/
def Good (n k : ℕ) : Prop := Odd k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → IsDePolignac (k + 2 ^ m)

/-- A355885(n): the smallest odd `k` such that `k + 2^m` is a de Polignac number for `m = 1..n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | Good n k}

theorem main : (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Good n k) ∧
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → a n = K := by
  sorry

end OMA.S_oeis_a355885
