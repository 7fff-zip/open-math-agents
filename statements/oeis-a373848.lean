import Mathlib

/-!
# The arithmetic derivative equals the primorial base exp only at 6 (OEIS A373848)

Source: https://oeis.org/A373848
Credit: @jarrettbranch

The comments of A373848 state: *It is conjectured that 5 is the only fixed point of A373842, which
would imply that x=6 is the only number for which A003415(x) = A276086(x).* Here A003415 is the
arithmetic derivative and A276086 the primorial base exp-function.

Conventions:
* The arithmetic derivative is `x' = Σ_{p ∣ x} v_p(x) · x/p` (so `0' = 1' = 0`).
* A276086: writing `x = Σ_i d_i · p_1 p_2 ⋯ p_i` in the primorial base (`0 ≤ d_i < p_{i+1}`),
  `A276086(x) = Π_i p_{i+1}^{d_i}`. It is computed digit by digit: divide by `2`, then `3`, then
  `5`, …, raising each prime to the remainder.
* `main` states the consequence quoted above: `x = 6` is the only `x` with `x' = A276086(x)`.
  (Checked for `x < 2·10^5`.)
-/

namespace OMA.S_oeis_a373848

/-- The arithmetic derivative A003415. -/
def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- `go n k` processes the primorial base digits of `n`, starting with the `k`-th prime. -/
noncomputable def go : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => Nat.nth Nat.Prime k ^ ((n + 1) % Nat.nth Nat.Prime k) *
      go ((n + 1) / Nat.nth Nat.Prime k) (k + 1)
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (Nat.prime_nth_prime k).one_lt

/-- The primorial base exp-function A276086. -/
noncomputable def pbe (n : ℕ) : ℕ := go n 0

/-- `6` is the only solution of `x' = A276086(x)`. -/
theorem main : ∀ x : ℕ, D x = pbe x → x = 6 := by
  sorry

end OMA.S_oeis_a373848
