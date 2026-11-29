import Mathlib

/-!
# OEIS A364332: longest prime-factor chains from prime(n) down to 2

Source: https://oeis.org/A364332
Credit: Sudharsan Rajendiran

A364332(n) = f(prime(n)), where f(2) = 0 and, for an odd prime `p`, f(p) = max {f(q) + 1 : q a prime
factor of p - 1}. A082449(m) is the smallest prime which takes at least `m` steps to reach 2 when the
map `p ↦ gpf(p - 1)` (greatest prime factor of `p - 1`) is iterated. Jianing Song (Apr 28 2024)
conjectured that the smallest prime `p` with f(p) = m is A082449(m), verified for `m ≤ 13`. We state
this for every `m ≥ 0`.

Conventions: both recursions are written with an explicit fuel parameter `k` (structural recursion);
since every prime factor of `p - 1` is smaller than `p`, fuel `p` is enough, and `f p = fAux p p`,
`steps p = stepsAux p p`. The greatest prime factor of `x` is `x.primeFactors.sup id`. The smallest
prime with a property is the `sInf` of the set of such primes.
-/

namespace OMA.S_oeis_a364332

/-- `f` with fuel `k`. -/
def fAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, p => if p ≤ 2 then 0 else (p - 1).primeFactors.sup fun q => fAux k q + 1

/-- f(p): the maximum of f(q) + 1 over prime factors `q` of `p - 1`, with f(2) = 0. -/
def f (p : ℕ) : ℕ := fAux p p

/-- The greatest prime factor of `x` (`0` if there is none). -/
def gpf (x : ℕ) : ℕ := x.primeFactors.sup id

/-- Number of steps of `p ↦ gpf (p - 1)` to reach 2, with fuel `k`. -/
def stepsAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, p => if p ≤ 2 then 0 else stepsAux k (gpf (p - 1)) + 1

/-- The number of steps for the prime `p` to reach 2 under `p ↦ gpf (p - 1)`. -/
def steps (p : ℕ) : ℕ := stepsAux p p

/-- A082449(m): the smallest prime taking at least `m` steps to reach 2. -/
noncomputable def A082449 (m : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ m ≤ steps p}

theorem main : ∀ m : ℕ, sInf {p : ℕ | p.Prime ∧ f p = m} = A082449 m := by
  sorry

end OMA.S_oeis_a364332
