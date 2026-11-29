import Mathlib

/-!
# MathOverflow 109229: lattice points in an l1 ball and the hypergeometric sum

Source: https://mathoverflow.net/questions/109229
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question recalls that the hypergeometric function 2F1(-n;-r;1;2) counts the integer points
x in Z^n with |x_1| + ... + |x_n| <= r, and that it is also given by the finite sum
sum_i C(n,i) C(r,i) 2^i (over 0 <= i <= min(n,r)). It then asks for an asymptotic formula.

Formalization notes:
* The asymptotic question is not formalized. We formalize the counting identity stated in the
  question, number of lattice points in the l1 ball of radius r in Z^n = sum_{i <= min(n,r)}
  C(n,i) C(r,i) 2^i, only for the finite range of parameters n <= 3 and r <= 5 (a special case).
  (The question's sum starts at i = 1; the term i = 0 equals 1 and is required for the count,
  so the sum here starts at i = 0.)
* The set of points is the set `{x : Fin n -> Z | sum |x i| <= r}` and its cardinality is
  `Set.ncard`.
-/

namespace OMA.S_mo_109229

theorem main : ∀ n r : ℕ, n ≤ 3 → r ≤ 5 →
    Set.ncard {x : Fin n → ℤ | ∑ i, |x i| ≤ (r : ℤ)} =
      ∑ i ∈ Finset.range (min n r + 1), n.choose i * r.choose i * 2 ^ i := by sorry

end OMA.S_mo_109229
