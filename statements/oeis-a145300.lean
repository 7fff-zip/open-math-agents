import Mathlib

/-!
# OEIS A145300: Maximal prime q with ceiling(sqrt(q*p_n))^2 - q*p_n a perfect square

Source: https://oeis.org/A145300
Credit: Sudharsan Rajendiran

A145300(n) is the maximal prime `q` such that `ceiling(sqrt(q * p_n))^2 - q * p_n` is a perfect
square, where `p_n` is the `n`-th prime. Vladimir Shevelev conjectured (Oct 09 2008) that
`lim_{n → ∞} (sqrt(a(n)) - sqrt(p_n)) = sqrt(2)`; we state this limit.

Conventions: `p n = Nat.nth Nat.Prime (n - 1)` (so `p 1 = 2`, offset 1); the ceiling of the square
root is `⌈Real.sqrt _⌉₊`; the maximum is `sSup` of the (finite, nonempty) set of such primes.
-/

namespace OMA.S_oeis_a145300

/-- The `n`-th prime, `p 1 = 2`. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A145300(n): the maximal prime `q` with `⌈√(q p_n)⌉^2 - q p_n` a perfect square. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {q : ℕ | q.Prime ∧
    IsSquare (⌈Real.sqrt ((q * p n : ℕ) : ℝ)⌉₊ ^ 2 - q * p n)}

theorem main :
    Filter.Tendsto (fun n : ℕ => Real.sqrt (a n) - Real.sqrt (p n)) Filter.atTop
      (nhds (Real.sqrt 2)) := by
  sorry

end OMA.S_oeis_a145300
