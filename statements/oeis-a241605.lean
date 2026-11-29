import Mathlib

/-!
# OEIS A241605: Fibonacci quadratic nonresidues below sqrt(p) log p

Source: https://oeis.org/A241605
Credit: Sudharsan Rajendiran

A241605(n) counts the Fibonacci numbers 0 < k < sqrt(prime(n)) log(prime(n)) that are quadratic
nonresidues modulo prime(n). Zhi-Wei Sun conjectured (Apr 2014): for an odd prime p let f(p) be the
least Fibonacci number which is a quadratic nonresidue modulo p. Then f(p) = o(p^0.7) as p tends to
infinity, and moreover f(p) = O(p^c) for any constant c > c_0 = log_2((1+sqrt 5)/2).

Conventions: Fibonacci numbers are the values of `Nat.fib`; m is a quadratic nonresidue modulo p iff
the residue of m in `ZMod p` is not a square (this excludes multiples of p). f(p) is the infimum
of such Fibonacci numbers (`sInf`, which would be 0 if none existed). Both asymptotic claims are
taken along primes p tending to infinity: eventually (for all large p that are prime) the bound
holds; o(p^0.7) means for every eps > 0 eventually f(p) <= eps p^0.7.
-/

namespace OMA.S_oeis_a241605

/-- f(p): the least Fibonacci number that is a quadratic nonresidue modulo `p`. -/
noncomputable def f (p : ℕ) : ℕ :=
  sInf {m : ℕ | (∃ i : ℕ, Nat.fib i = m) ∧ ¬ IsSquare (m : ZMod p)}

theorem main :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in Filter.atTop,
      p.Prime → (f p : ℝ) ≤ ε * (p : ℝ) ^ ((7 : ℝ) / 10)) ∧
    (∀ c : ℝ, Real.logb 2 Real.goldenRatio < c → ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop,
      p.Prime → (f p : ℝ) ≤ C * (p : ℝ) ^ c) := by
  sorry

end OMA.S_oeis_a241605
