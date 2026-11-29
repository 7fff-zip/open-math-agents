import Mathlib

/-!
# OEIS A338615: first prime p with q r mod p = q r mod s = 12 n

Source: https://oeis.org/A338615
Credit: Sudharsan Rajendiran

A338615(n) (offset 1) is the first prime `p` such that `q*r mod p = q*r mod s = 12*n`, where
`q, r, s` are the next three primes after `p` (terms 101, 37, 1931, 53, 73, ...). J. M. Bergot and
Robert Israel (Nov 2020) note that prime gaps `q - p = 2`, `r - q = 6n - 2`, `s - r = 2` give a
candidate, that Dickson's conjecture implies there are infinitely many such `p`, and thus that
`a(n)` should always exist. We state this: Dickson's conjecture implies, for every `n >= 1`,
(1) there are infinitely many primes `p` whose next three primes are `p + 2`, `p + 6n`, `p + 6n + 2`,
and (2) some prime `p` satisfies `q*r mod p = q*r mod s = 12*n`, i.e. `a(n)` exists.

Conventions: `P k = Nat.nth Nat.Prime k` (so `P 0 = 2`); for `p = P k` the next three primes are
`P (k+1)`, `P (k+2)`, `P (k+3)`; infinitude of primes is stated for the index set. Dickson's
conjecture: for any finitely many linear forms `c_i * n + b_i` with integers `c_i >= 1`, `b_i`, if no
prime divides the product of the forms for every integer `n`, then there are infinitely many natural
numbers `n` at which all forms are (positive) primes.
-/

namespace OMA.S_oeis_a338615

/-- The `k`-th prime, `P 0 = 2`. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- Dickson's conjecture on simultaneous prime values of linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, 0 < c i * n + b i ∧ (c i * n + b i).natAbs.Prime}

theorem main :
    Dickson → ∀ n : ℕ, 1 ≤ n →
      Set.Infinite {k : ℕ | P (k + 1) = P k + 2 ∧ P (k + 2) = P k + 6 * n ∧
        P (k + 3) = P k + 6 * n + 2} ∧
      ∃ k : ℕ, P (k + 1) * P (k + 2) % P k = 12 * n ∧
        P (k + 1) * P (k + 2) % P (k + 3) = 12 * n := by
  sorry

end OMA.S_oeis_a338615
