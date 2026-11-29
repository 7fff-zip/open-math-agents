import Mathlib

/-!
# OEIS A210467

A210467: Let p_(3,2)(m) be the m-th prime == 2 (mod 3). Then a(n) is the smallest p_(3,2)(m)
such that the interval (p_(3,2)(m)*n, p_(3,2)(m+1)*n) contains exactly one prime == 2 (mod 3).

Source: https://oeis.org/A210467 (offset 2; data 2, 2, 101, 263, 1097, 251, ...)

Comment (Vladimir Shevelev): Conjectures: (1) If q is the nearest prime > a(n), then
q-a(n) = 2 or 6 and both of these cases occur infinitely many times. (2) If q-a(n) = 2, then
also q is lesser of a pair of cousin primes q and q+4.

Formalization:
* `p32 m` is the prime == 2 (mod 3) of index `m`, counted from `0` (`p32 0 = 2`, `p32 1 = 5`),
  so `p32 m` and `p32 (m + 1)` are consecutive such primes.
* `cnt x y` counts the primes == 2 (mod 3) in the open interval `(x, y)`.
* Since `p32` is increasing, the smallest `p32 m` with the interval property is `p32` of the
  least such index `m`; `a n` takes that index as an infimum.
* `nextPrime x` is the least prime `> x` (the nearest prime above `x`).
* `main` is the conjunction of both conjectures, for all `n` in the sequence's domain `n ≥ 2`.
-/

namespace OMA.S_oeis_a210467

/-- The primes congruent to 2 modulo 3. -/
def P32 (p : ℕ) : Prop := p.Prime ∧ p % 3 = 2

instance : DecidablePred P32 := fun p => inferInstanceAs (Decidable (p.Prime ∧ p % 3 = 2))

/-- `p32 m`: the prime == 2 (mod 3) of index `m` (from `0`). -/
noncomputable def p32 (m : ℕ) : ℕ := Nat.nth P32 m

/-- The number of primes == 2 (mod 3) in the open interval `(x, y)`. -/
def cnt (x y : ℕ) : ℕ := ((Finset.Ioo x y).filter P32).card

/-- A210467(n): the smallest `p32 m` such that `(p32 m * n, p32 (m + 1) * n)` contains exactly one
prime == 2 (mod 3). -/
noncomputable def a (n : ℕ) : ℕ := p32 (sInf {m : ℕ | cnt (p32 m * n) (p32 (m + 1) * n) = 1})

/-- The nearest prime greater than `x`. -/
noncomputable def nextPrime (x : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ x < q}

/-- Shevelev's conjectures (1) and (2) for A210467. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → nextPrime (a n) - a n = 2 ∨ nextPrime (a n) - a n = 6) ∧
    {n : ℕ | 2 ≤ n ∧ nextPrime (a n) - a n = 2}.Infinite ∧
    {n : ℕ | 2 ≤ n ∧ nextPrime (a n) - a n = 6}.Infinite ∧
    (∀ n : ℕ, 2 ≤ n → nextPrime (a n) - a n = 2 → (nextPrime (a n) + 4).Prime) := by
  sorry

end OMA.S_oeis_a210467
