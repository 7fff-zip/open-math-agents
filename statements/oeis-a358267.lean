import Mathlib

/-!
# OEIS A358267: conjectured permutation of the positive integers

Source: https://oeis.org/A358267
Credit: @max-otc

Claim: the sequence a (a(1)=1, a(2)=2, then rules (i)-(iii)) is a permutation of the positive integers.
Conventions: offset 1; 'novel' means not among the earlier terms; the squarefree kernel is the product of the prime factors.
Rule (i) applies when no prime of a(n-1) divides a(n-2), rule (iii) when all of them do, and rule (ii) otherwise.
Not stated here: the vague remark that primes appear slowest and in natural order.
-/

namespace OMA.S_oeis_a358267

/-- Least positive multiple of `k` not in the list `L`. -/
noncomputable def lm (L : List ℕ) (k : ℕ) : ℕ := sInf {m | 0 < m ∧ k ∣ m ∧ m ∉ L}

/-- Least positive number not in the list `L`. -/
noncomputable def unused (L : List ℕ) : ℕ := sInf {m | 0 < m ∧ m ∉ L}

/-- Next term, given the history in reverse order (most recent first). -/
noncomputable def next : List ℕ → ℕ
  | x :: y :: t =>
    let P := x.primeFactors
    let Q := P.filter (fun p => ¬ p ∣ y)
    if Q = P then lm (x :: y :: t) (∏ p ∈ P, p)
    else if Q = ∅ then unused (x :: y :: t)
    else sInf ((fun p => lm (x :: y :: t) p) '' (Q : Set ℕ))
  | _ => 0

/-- Reverse history after `k` steps; it starts as the terms a(2), a(1). -/
noncomputable def hist : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (hist k) :: hist k

/-- The sequence, with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := ((hist n).reverse).getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a358267
