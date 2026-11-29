import Mathlib

/-!
# OEIS A372368: a primorial-radical driven permutation candidate

Source: https://oeis.org/A372368
Credit: Sudharsan Rajendiran

A372368: `a(1) = 1`. Thereafter, if A007947(a(n-1)) (the radical of `a(n-1)`) is a term of A002110
(the primorials `1, 2, 6, 30, ...`), then `a(n)` is the smallest prime not already in the sequence;
otherwise `a(n)` is the smallest novel multiple of `p`, the greatest prime below
`g = gpf(a(n-1))`. The entry conjectures that this sequence is a permutation of the positive
integers.

Conventions: the radical is the product of the distinct prime factors; a number is a primorial if
it equals `primorial k` for some `k` (Mathlib's `primorial k` is the product of primes `≤ k`, so
`primorial 0 = primorial 1 = 1`). The otherwise case only occurs when `gpf(a(n-1)) ≥ 3` (a power of
`2` has radical `2` or `1`), so the greatest prime below it exists. A novel multiple is a positive
multiple not already in the sequence. We build the sequence as a growing list `seqList k` of its
first `k + 1` terms; `a n` is the `n`-th term (1-indexed). The permutation statement: every
positive integer is `a n` for exactly one `n ≥ 1`, and all terms are positive.
-/

namespace OMA.S_oeis_a372368

/-- The radical of `n`: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- `r` is a primorial (a term of A002110). -/
def IsPrimorial (r : ℕ) : Prop :=
  ∃ k : ℕ, primorial k = r

/-- The greatest prime factor of `n`. -/
noncomputable def gpf (n : ℕ) : ℕ :=
  sSup (n.primeFactors : Set ℕ)

/-- The greatest prime below `g`. -/
noncomputable def primeBelow (g : ℕ) : ℕ :=
  sSup {p : ℕ | Nat.Prime p ∧ p < g}

open Classical in
/-- The first `k + 1` terms of A372368. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    seqList k ++
      [if IsPrimorial (rad ((seqList k).getD ((seqList k).length - 1) 0)) then
          sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqList k}
        else
          sInf {m : ℕ | 0 < m ∧
            primeBelow (gpf ((seqList k).getD ((seqList k).length - 1) 0)) ∣ m ∧
            m ∉ seqList k}]

/-- A372368(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (seqList n).getD (n - 1) 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧ (∀ m : ℕ, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a372368
