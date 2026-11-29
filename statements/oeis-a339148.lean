import Mathlib

/-!
# OEIS A339148: Insulated primes

Source: https://oeis.org/A339148
Credit: Sudharsan Rajendiran

The degree of insulation `D(p)` of a prime `p` measures how far `p` is from its neighbouring
primes, and the `n`-th prime is insulated if `D(prime(n)) > D(prime(n+1))` and
`D(prime(n)) > D(prime(n-1))`. A339148 lists the insulated primes in increasing order (offset 1).
The OEIS entry (Abhimanyu Kumar, Nov 2020) conjectures that `a(n) ~ c * n^(1+epsilon)` as `n → ∞`
for some constants `c` and `epsilon`; we read this as: there exist real `c > 0` and `epsilon > 0`
with `a(n)` asymptotically equivalent to `c * n^(1+epsilon)`.

Conventions: we follow the PARI program of the entry (Andrew Howroyd), which reproduces the data:
`D(p) = min(nextprime(p) - p - 1, p - precprime(p))`, where for `p = 2` the previous prime is taken
to be `0`. (The verbal definition with an inclusive interval would give `p - precprime(p) - 1` as
the second argument, which does not reproduce the data.) Primes are indexed from `0` via
`Nat.nth Nat.Prime`, so `P i` is the `(i+1)`-th prime and `P 0 = 2`; only primes `P i` with
`i ≥ 1` are considered (the first prime has no predecessor). `a n = Nat.nth Insulated (n - 1)`.
-/

namespace OMA.S_oeis_a339148

/-- The `i`-th prime, indexed from `0` (so `P 0 = 2`). -/
noncomputable def P (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- The degree of insulation of the prime `P i`, as in the PARI program of the entry:
`min(P (i+1) - P i - 1, P i - P (i-1))`, with the previous prime of `2` taken to be `0`. -/
noncomputable def D (i : ℕ) : ℕ :=
  min (P (i + 1) - P i - 1) (P i - if i = 0 then 0 else P (i - 1))

/-- `m` is an insulated prime: `m = P i` with `i ≥ 1`, `D i > D (i + 1)` and `D i > D (i - 1)`. -/
def Insulated (m : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ m = P i ∧ D (i + 1) < D i ∧ D (i - 1) < D i

/-- A339148(n): the `n`-th insulated prime (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Insulated (n - 1)

/-- Conjecture: `a(n) ~ c * n^(1+epsilon)` for some constants `c > 0`, `epsilon > 0`. -/
theorem main :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ (1 + ε)) := by
  sorry

end OMA.S_oeis_a339148
