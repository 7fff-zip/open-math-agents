import Mathlib

/-!
# OEIS A293715

A293715: Numbers k such that A007755(k) is prime.

Source: https://oeis.org/A293715 (offset 1; data 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, ...)

Comment: Shapiro conjectured that A007755(n) is prime for all n > 1, and verified it up to
n = 10. Mills showed that A007755(34) = (2^16+1)^2 is composite.

A007755(n) is the smallest number that takes n-1 steps to reach 1 under iteration of the Euler
totient function (offset 1; data 1, 2, 3, 5, 11, 17, 41, 83, 137, 257, 641, 1097, 2329, ...).

Formalization:
* `steps m` is the least number of applications of `Nat.totient` that take `m` to `1`.
* `A007755 n` is the least positive `m` with `steps m = n - 1`. (The positivity condition
  excludes `0`, which never reaches `1`.)
* `main` is Shapiro's conjecture: `A007755 n` is prime for every `n > 1`.
-/

namespace OMA.S_oeis_a293715

/-- The number of iterations of the Euler totient function needed to take `m` to `1`. -/
noncomputable def steps (m : ℕ) : ℕ := sInf {k : ℕ | Nat.totient^[k] m = 1}

/-- A007755(n): the smallest positive number taking `n - 1` totient steps to reach `1`. -/
noncomputable def A007755 (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ steps m = n - 1}

/-- Shapiro's conjecture: A007755(n) is prime for all `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → (A007755 n).Prime := by
  sorry

end OMA.S_oeis_a293715
