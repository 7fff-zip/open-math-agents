import Mathlib

/-!
# OEIS A354950: squarefree twin-prime averages with largest prime divisor prime(n)

Source: https://oeis.org/A354950
Credit: Sudharsan Rajendiran

A354950(n) is the number of squarefree numbers `q` whose largest prime divisor is `prime(n)` and that
are averages of twin prime pairs (`q - 1` and `q + 1` both prime). The entry conjectures that
`lim_{n -> oo} log(a(n)) / (n log n) = c ~ 0.13...`.

Formalization: offset 1, `prime(n) = Nat.nth Nat.Prime (n - 1)`; the set counted is finite since such
`q` divide the primorial of `prime(n)`. We read `c ~ 0.13...` as: the limit `c` exists and
`0.13 <= c < 0.14`.
-/

namespace OMA.S_oeis_a354950

/-- The greatest prime factor of `m` (`0` for `m <= 1`). -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- A354950(n): squarefree `q` with `gpf(q) = prime(n)` and `q - 1`, `q + 1` both prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  {q : ℕ | Squarefree q ∧ gpf q = Nat.nth Nat.Prime (n - 1) ∧ (q - 1).Prime ∧ (q + 1).Prime}.ncard

theorem main :
    ∃ c : ℝ, Filter.Tendsto (fun n : ℕ => Real.log (a n) / (n * Real.log n)) Filter.atTop (nhds c) ∧
      (0.13 : ℝ) ≤ c ∧ c < 0.14 := by
  sorry

end OMA.S_oeis_a354950
