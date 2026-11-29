import Mathlib

/-!
# OEIS A399309: Deterministic random Fibonacci sequence with signs from A191232

Source: https://oeis.org/A399309
Credit: Sudharsan Rajendiran

A399309 is the deterministic version of the random Fibonacci sequence: `a(0) = 0`, `a(1) = 1`, and
for `n ≥ 2`, `a(n) = a(n-1) + a(n-2)` if `A191232(n-1) = 1`, otherwise `a(n) = a(n-1) - a(n-2)`,
where A191232 is the concatenation of the primes written in base 2 (the binary digits of the binary
Copeland-Erdős constant). The entry conjectures `lim_{n->oo} |a(n)|^(1/n) = 1.1319882487943...`
(A078416), Viswanath's constant.

Conventions: `A191232 i` (for `i ≥ 1`) is the `i`-th digit of the word obtained by concatenating
the base-2 representations (most significant digit first) of `2, 3, 5, 7, ...`; the first `i`
primes already contribute at least `i` digits. Viswanath's constant has no known closed form; we
state that the limit exists and agrees with the decimal expansion given in the entry,
`1.1319882487943 ≤ c < 1.1319882487944`. The `n`-th root is `|a n| ^ (1/n)` with real exponent.
-/

namespace OMA.S_oeis_a399309

/-- A191232(i), `i ≥ 1`: the `i`-th binary digit of the concatenation of the primes in base 2. -/
noncomputable def A191232 (i : ℕ) : ℕ :=
  ((List.range i).flatMap fun k => (Nat.digits 2 (Nat.nth Nat.Prime k)).reverse).getD (i - 1) 0

/-- A399309: `a 0 = 0`, `a 1 = 1`, `a (n+2) = a (n+1) ± a n` with sign `+` iff `A191232 (n+1) = 1`. -/
noncomputable def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => if A191232 (n + 1) = 1 then a (n + 1) + a n else a (n + 1) - a n

theorem main : ∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (|(a n : ℝ)|) ^ ((1 : ℝ) / n))
    Filter.atTop (nhds c) ∧ 1.1319882487943 ≤ c ∧ c < 1.1319882487944 := by
  sorry

end OMA.S_oeis_a399309
