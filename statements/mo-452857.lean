import Mathlib

/-!
# mo-452857: a sequence whose block sums give OEIS A343685
Source: https://mathoverflow.net/questions/452857 (Aug 16 2023)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question lets a(n) be OEIS A343685,

  a(0) = 1,   a(n) = 2 n a(n-1) + Sum_{j=0..n-1} binomial(n, j) (n-j-1)! a(j),

lets wt(n) be the binary weight (wt(2n+1) = wt(n) + 1, wt(2n) = wt(n), wt(0) = 0), f(n) be OEIS
A025480 (f(2n+1) = f(n), f(2n) = n), and defines

  g(n, 0) = n,   g(n, m) = f(g(n, m-1) - 1),
  b(0) = 1,   b(n) = b(floor(n/2)) + Sum_{j=1..wt(n)} ((-1)^(j-1) / j) b(g(n, j)),
  s(n) = Sum_{j=0..2^n-1} b(j).

It conjectures that n! s(n) = a(n).

Reading of the source:
* wt and f are the functions on the natural numbers given by the stated recurrences.
* g(n, j) for 1 <= j <= wt(n) is n with its j lowest 1-bits and everything below them removed, so
  in g(n, m) = f(g(n, m-1) - 1) the subtraction is only applied to positive numbers there; Lean's
  truncated subtraction is used.
* b has rational values. The statement is about every b with b(0) = 1 that satisfies the
  recurrence for all n >= 1; there is exactly one, because floor(n/2) < n and g(n, j) < n for
  n >= 1 and j >= 1. Likewise a is any integer sequence with a(0) = 1 that satisfies its
  recurrence for all n >= 1.
-/

namespace OMA.S_mo_452857

/-- The binary weight: `wt(0) = 0`, `wt(2n) = wt(n)`, `wt(2n+1) = wt(n) + 1`. -/
def wt : ℕ → ℕ
  | 0 => 0
  | n + 1 => wt ((n + 1) / 2) + (n + 1) % 2
decreasing_by omega

/-- OEIS A025480: `f(2n) = n`, `f(2n+1) = f(n)`. -/
def f : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then (n + 1) / 2 else f ((n + 1) / 2)
decreasing_by omega

/-- `g(n, 0) = n`, `g(n, m) = f(g(n, m-1) - 1)`. -/
def g (n : ℕ) : ℕ → ℕ
  | 0 => n
  | m + 1 => f (g n m - 1)

theorem main : ∀ (a : ℕ → ℤ) (b : ℕ → ℚ),
    a 0 = 1 →
    (∀ n : ℕ, 1 ≤ n → a n = 2 * (n : ℤ) * a (n - 1) +
      ∑ j ∈ Finset.range n, (n.choose j : ℤ) * ((n - j - 1).factorial : ℤ) * a j) →
    b 0 = 1 →
    (∀ n : ℕ, 1 ≤ n → b n = b (n / 2) +
      ∑ j ∈ Finset.Icc 1 (wt n), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g n j)) →
    ∀ n : ℕ, (n.factorial : ℚ) * ∑ k ∈ Finset.range (2 ^ n), b k = (a n : ℚ) := by
  sorry

end OMA.S_mo_452857
