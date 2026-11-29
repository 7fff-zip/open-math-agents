import Mathlib

/-!
# OEIS A344176: alternating parity Yellowstone permutation

Source: https://oeis.org/A344176
Credit: Sudharsan Rajendiran

A344176 (offset 1): `a(n) = n` for `n <= 3`; otherwise `a(n)` is the smallest number not occurring
earlier having at least one common factor with `a(n-2)` but none with `a(n-1)`, with the condition
that the terms alternate parity. The entry observes that, even with the alternating parity condition,
the primes seem to appear in their natural order (as conjectured for the Yellowstone permutation
A098550), except for `11` and `13`, which appear in reverse order. We state this conjecture.

Conventions: the sequence is not built explicitly; the theorem quantifies over every `A : ℕ → ℕ`
satisfying the defining rule on indices `n ≥ 1` (the value `A 0` is unused), which determines `A`
uniquely. For `n ≥ 4`, `A n` is the least `k` such that `k ≠ A i` for all `1 ≤ i < n`,
`gcd(k, A(n-2)) > 1`, `gcd(k, A(n-1)) = 1` and `k` has the opposite parity to `A(n-1)`.
Natural order means: whenever primes `p < q` with `(p, q) ≠ (11, 13)` occur as `A i = p` and
`A j = q`, then `i < j`; and `13` occurs before `11`.
-/

namespace OMA.S_oeis_a344176

/-- The candidate set for the term at index `n ≥ 4`, given the earlier terms of `A`. -/
def Cand (A : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {k : ℕ | (∀ i : ℕ, 1 ≤ i → i < n → A i ≠ k) ∧ 1 < Nat.gcd k (A (n - 2)) ∧
    Nat.Coprime k (A (n - 1)) ∧ k % 2 ≠ A (n - 1) % 2}

/-- `A` is the sequence A344176 (on indices `n ≥ 1`). -/
def IsSeq (A : ℕ → ℕ) : Prop :=
  A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 3 ∧ ∀ n : ℕ, 4 ≤ n → IsLeast (Cand A n) (A n)

theorem main :
    ∀ A : ℕ → ℕ, IsSeq A →
      (∀ p q i j : ℕ, p.Prime → q.Prime → p < q → ¬ (p = 11 ∧ q = 13) → 1 ≤ i → 1 ≤ j →
          A i = p → A j = q → i < j) ∧
        ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ A i = 13 ∧ A j = 11 := by
  sorry

end OMA.S_oeis_a344176
