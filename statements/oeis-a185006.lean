import Mathlib

/-!
# OEIS A185006: Ramanujan primes R_(4,1)(n)

Source: https://oeis.org/A185006
Credit: Sudharsan Rajendiran

A185006(n) is the smallest number such that if `x >= a(n)`, then
`pi_(4,1)(x) - pi_(4,1)(x/2) >= n`, where `pi_(4,1)(x)` is the number of primes `== 1 (mod 4)`
that are `<= x`. Shevelev, Greathouse and Moses conjecture that `a(n) <= A104272(3n)` for all
`n >= 1`, where A104272(m) is the m-th Ramanujan prime: the smallest number `R_m` such that
`pi(x) - pi(x/2) >= m` for all `x >= R_m`.

Since `a(n)` is the least threshold beyond which the count is at least `n`, the inequality
`a(n) <= A104272(3n)` says exactly that `pi_(4,1)(x) - pi_(4,1)(x/2) >= n` for every
`x >= A104272(3n)`; we state it in this form (which does not rely on the junk value of `sInf`).

Conventions: `pi(x) - pi(x/2)` counts the primes in the interval `(x/2, x]`. Both counting
functions only change at integers (a prime `p` enters at `x = p` and leaves at `x = 2p`), so it is
enough to let `x` range over natural numbers, with `(x/2, x]` realised as `Finset.Ioc (x / 2) x`
(floor division; for integer `p`, `p > x/2` iff `p > floor(x/2)`).
-/

namespace OMA.S_oeis_a185006

/-- `pi(x) - pi(x/2)`: the number of primes in `(x/2, x]`. -/
def cntAll (x : ℕ) : ℕ :=
  ((Finset.Ioc (x / 2) x).filter Nat.Prime).card

/-- `pi_(4,1)(x) - pi_(4,1)(x/2)`: the number of primes `p == 1 (mod 4)` in `(x/2, x]`. -/
def cnt (x : ℕ) : ℕ :=
  ((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p % 4 = 1)).card

/-- A104272(m), the m-th Ramanujan prime: the least `R` with `pi(x) - pi(x/2) >= m` for all
`x >= R`. -/
noncomputable def ramanujanPrime (m : ℕ) : ℕ :=
  sInf {R : ℕ | ∀ x : ℕ, R ≤ x → m ≤ cntAll x}

/-- Conjecture: for all `n >= 1`, `A185006(n) <= A104272(3n)`, i.e. every `x >= A104272(3n)` has at
least `n` primes `== 1 (mod 4)` in `(x/2, x]`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ, ramanujanPrime (3 * n) ≤ x → n ≤ cnt x := by
  sorry

end OMA.S_oeis_a185006
