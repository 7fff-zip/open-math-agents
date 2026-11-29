import Mathlib

/-!
# OEIS A328936: imprimitive Carmichael numbers below 10^n

Source: https://oeis.org/A328936
Credit: Sudharsan Rajendiran

A328936(n) is the number of imprimitive Carmichael numbers (A328935) below `10^n`. A Carmichael
number `m` with prime factorization `m = p_1 * ... * p_k` is imprimitive if
`g(m) = gcd(p_1 - 1, ..., p_k - 1) > sqrt(lambda(m))`, where `lambda` is the Carmichael function.
Granville and Pomerance conjectured that most Carmichael numbers are primitive, i.e.
`lim_{n -> oo} a(n) / A055553(n) = 0`, where A055553(n) is the number of Carmichael numbers below `10^n`.

Conventions: a Carmichael number is a composite `m > 1` with `a^(m-1) = 1 (mod m)` for every `a`
coprime to `m`; `lambda(m)` is the exponent of the unit group of `ZMod m` (the Carmichael function
A002322); `g(m)` is the gcd of `p - 1` over the prime factors `p` of `m`. The ratio is taken in `ℝ`
(with the junk value `0` when there are no Carmichael numbers below `10^n`, which does not affect the limit).
-/

namespace OMA.S_oeis_a328936

/-- Carmichael numbers (A002997): composite `m > 1` with `a^(m-1) ≡ 1 (mod m)` for all `a` coprime to `m`. -/
def IsCarmichael (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ ∀ a : ℕ, Nat.Coprime a m → a ^ (m - 1) ≡ 1 [MOD m]

/-- The Carmichael function `lambda(m)` (A002322): the exponent of the unit group of `ZMod m`. -/
noncomputable def carmichaelLambda (m : ℕ) : ℕ := Monoid.exponent (ZMod m)ˣ

/-- `g(m)`: the gcd of `p - 1` over the prime factors `p` of `m` (A258409). -/
def g (m : ℕ) : ℕ := m.primeFactors.gcd (fun p => p - 1)

/-- Imprimitive Carmichael numbers (A328935): Carmichael numbers with `g(m) > sqrt(lambda(m))`. -/
def IsImprimitive (m : ℕ) : Prop :=
  IsCarmichael m ∧ Real.sqrt (carmichaelLambda m) < (g m : ℝ)

/-- A055553(n): the number of Carmichael numbers below `10^n`. -/
noncomputable def carmCount (n : ℕ) : ℕ := {m : ℕ | m < 10 ^ n ∧ IsCarmichael m}.ncard

/-- A328936(n): the number of imprimitive Carmichael numbers below `10^n`. -/
noncomputable def a (n : ℕ) : ℕ := {m : ℕ | m < 10 ^ n ∧ IsImprimitive m}.ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (carmCount n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a328936
