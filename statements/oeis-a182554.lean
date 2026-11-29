import Mathlib

/-!
# OEIS A182554: non-squarefree Fibonacci pseudoprimes

Source: https://oeis.org/A182554
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A182554 lists the composite numbers `k` that divide `Fibonacci(k+1)` or `Fibonacci(k-1)`
(`323, 377, 442, 1891, 2737, …`). The entry states: any nonsquarefree term is divisible by
the square of a Fibonacci-Wieferich prime, i.e. a prime `p` such that `Fibonacci(j) ≡ 0 (mod p^2)`
for some `j` not divisible by `p`. (The remarks that no Fibonacci-Wieferich prime is known and
that infinitely many are conjectured to exist are commentary, not part of the claim.)

Conventions:
* `Fibonacci` is `Nat.fib` (`fib 0 = 0`, `fib 1 = 1`), matching OEIS A000045.
* Composite means `1 < k` and `k` not prime.
* A Fibonacci-Wieferich prime is a prime `p` with `p^2 ∣ fib j` for some natural `j` with
  `¬ p ∣ j` (so `j ≠ 0` automatically).
-/

namespace OMA.S_oeis_a182554

/-- Membership in A182554: composite `k` dividing `fib (k+1)` or `fib (k-1)`. -/
def IsTerm (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ (k ∣ Nat.fib (k + 1) ∨ k ∣ Nat.fib (k - 1))

/-- A Fibonacci-Wieferich prime: `p^2` divides `fib j` for some `j` not divisible by `p`. -/
def IsFibWieferich (p : ℕ) : Prop :=
  p.Prime ∧ ∃ j : ℕ, ¬ p ∣ j ∧ p ^ 2 ∣ Nat.fib j

/-- Every nonsquarefree term of A182554 is divisible by the square of a
Fibonacci-Wieferich prime. -/
theorem main : ∀ k : ℕ, IsTerm k → ¬ Squarefree k →
    ∃ p : ℕ, IsFibWieferich p ∧ p ^ 2 ∣ k := by
  sorry

end OMA.S_oeis_a182554
