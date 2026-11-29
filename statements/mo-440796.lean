import Mathlib

/-!
# MathOverflow 440796: a recurrence for the Narayana numbers

Source: https://mathoverflow.net/questions/440796
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question defines the Narayana numbers N_{n,k} = (1/(k+1)) C(n,k) C(n+1,k) for 0 <= k <= n
(and N_{n,k} = 0 otherwise) and states that they satisfy, with N_{0,k} = [k = 0],
  C(n+2,2) N_{n,k} = C(2n+2-k,2) N_{n-1,k-1} + (k+1)(2n+1-k) N_{n-1,k} + C(k+2,2) N_{n-1,k+1}.
It then asks for a combinatorial interpretation of this recurrence.

Formalization notes:
* The combinatorial-interpretation question is not formalized. We formalize the stated
  mathematical content: the initial values N_{0,k} = [k = 0] and the recurrence for every n >= 1
  and every k >= 0 (written with n+1 in place of n).
* N is the explicit formula in the rationals, zero when k > n. The term N_{n-1,k-1} is omitted
  (it is zero) when k = 0. In the binomial C(2n+2-k,2) the subtraction is truncated; this only
  matters when k > 2n+2, where every N term in the identity vanishes.
-/

namespace OMA.S_mo_440796

/-- The Narayana number `N_{n,k} = (1/(k+1)) C(n,k) C(n+1,k)`, and `0` for `k > n`. -/
def N (n k : ℕ) : ℚ :=
  if k ≤ n then (n.choose k : ℚ) * ((n + 1).choose k : ℚ) / ((k : ℚ) + 1) else 0

theorem main : (∀ k : ℕ, N 0 k = if k = 0 then 1 else 0) ∧
    ∀ n k : ℕ, ((n + 3).choose 2 : ℚ) * N (n + 1) k =
      (if k = 0 then 0 else ((2 * (n + 1) + 2 - k).choose 2 : ℚ) * N n (k - 1)) +
      ((k : ℚ) + 1) * (2 * ((n : ℚ) + 1) + 1 - k) * N n k +
      ((k + 2).choose 2 : ℚ) * N n (k + 1) := by sorry

end OMA.S_mo_440796
