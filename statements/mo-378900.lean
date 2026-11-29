import Mathlib

/-!
# Stirling number bounds and polynomials and the Lambert W function

Source: https://mathoverflow.net/questions/378900/stirling-number-bounds-and-polynomials-and-the-lambert-w-function
Credit: @xor2k

The question (MathOverflow 378900) reads, in the part that is formalized here:
  Let s(n,k) be the (signed) Stirling numbers of the first kind. [...]
  What I know: from the recursion for s(n,k) it is immediate to deduce that
  |s(n,k)| <= 2^n n!/k! . There are probably better (simple) bounds. If we keep a bound of this
  shape, it seems experimentally that 2^n can be replaced by 1.6^n. Is this true ?

What is stated: the answer YES to this yes-or-no question, that is, the bound
|s(n,k)| <= 1.6^n n!/k! for all natural numbers n and k. The post asks several further
questions (a simple upper bound for the polynomials L_n(x), whether L_n is real-rooted, the
asymptotics of its largest root and the value of a constant a); they are open-ended or not
settled on the page and are not stated.

Conventions:
* `s n k` is the signed Stirling number of the first kind, defined by its usual recursion
  s(0,0) = 1, s(0,k+1) = 0, s(n+1,0) = 0, s(n+1,k+1) = s(n,k) - n s(n,k+1),
  so that x(x-1)...(x-n+1) = sum_k s(n,k) x^k.
* 1.6 is written as the real number 8/5; the inequality is stated in the reals.
* The bound is stated for all natural numbers n and k (including k = 0 and k > n, where
  s(n,k) = 0 unless n = k = 0, so these cases are trivially true).
-/

namespace OMA.S_mo_378900

/-- The signed Stirling numbers of the first kind `s(n,k)`. -/
def s : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => s n k - n * s n (k + 1)

/-- The bound `|s(n,k)| ≤ 1.6^n n!/k!` holds for all `n` and `k`. -/
theorem main : ∀ n k : ℕ,
    (|s n k| : ℝ) ≤ (8 / 5 : ℝ) ^ n * (n.factorial : ℝ) / (k.factorial : ℝ) := by
  sorry

end OMA.S_mo_378900
