import Mathlib

/-!
# OEIS A387759: alternating share-a-factor / coprime rule, starting 1, 4, 9

Source: https://oeis.org/A387759
Credit: Sudharsan Rajendiran

A387759 is the lexicographically earliest infinite sequence of distinct positive numbers such that,
for `n > 2`, `a(n)` shares a factor with `a(n-1)` and is coprime to `a(n-2)` if `a(n-1) < a(n-2)`,
else it is coprime to `a(n-1)` and shares a factor with `a(n-2)` if `a(n-1) > a(n-2)`; it starts with
`a(1) = 1, a(2) = 4, a(3) = 9`. The sequence begins 1, 4, 9, 10, 21, 20, 22, 15, 25, 6, ... The OEIS
entry conjectures that the sequence contains all positive integers other than the primes.

Conventions: sequences are `f : ℕ → ℕ` indexed from 1 (the value at 0 is ignored); sharing a factor
is `1 < Nat.gcd`. Since `a(1), a(2), a(3)` are given (and `a(3) = 9` cannot satisfy the rule with
`a(1) = 1`), the rule is imposed for `n ≥ 4`. `Good f` says that `f` is an infinite sequence of
distinct positive numbers with these initial values obeying the rule. Lexicographically earliest is
realised greedily: `terms k = [a(1), ..., a(k)]` and `a(k+1)` is the least `v` such that some good
sequence extends `terms k` with `f (k+1) = v`. The conjecture is stated as: the set of values
`a(n)`, `n ≥ 1`, is the set of positive non-primes.
-/

namespace OMA.S_oeis_a387759

/-- The rule for `a(n)` given `a(n-2) = p` and `a(n-1) = q`. -/
def Rule (p q v : ℕ) : Prop :=
  (q < p → 1 < Nat.gcd v q ∧ Nat.gcd v p = 1) ∧ (p < q → Nat.gcd v q = 1 ∧ 1 < Nat.gcd v p)

/-- `f` (indexed from 1) is an infinite sequence of distinct positive numbers starting 1, 4, 9
and obeying the rule. -/
def Good (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ f 2 = 4 ∧ f 3 = 9 ∧ (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 4 ≤ n → Rule (f (n - 2)) (f (n - 1)) (f n)

/-- `terms k = [a(1), ..., a(k)]`, built by the lexicographically earliest choice. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++
      [sInf {v | ∃ f, Good f ∧ (∀ i < k, f (i + 1) = (terms k).getD i 0) ∧ f (k + 1) = v}]

/-- A387759(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : a '' {n | 1 ≤ n} = {m | 1 ≤ m ∧ ¬ m.Prime} := by
  sorry

end OMA.S_oeis_a387759
