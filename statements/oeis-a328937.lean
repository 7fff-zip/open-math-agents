import Mathlib

/-!
# OEIS A328937: imprimitive 3-Carmichael numbers below 10^n

Source: https://oeis.org/A328937
Credit: Sudharsan Rajendiran

A328937(n) is the number of imprimitive 3-Carmichael numbers (A087788 and A328935) below `10^n`.
A Carmichael number `m` with prime factorization `m = p_1 * ... * p_k` is imprimitive if
`g(m) = gcd(p_1 - 1, ..., p_k - 1) > sqrt(lambda(m))`, where `lambda` is the Carmichael function;
a 3-Carmichael number is a Carmichael number that is a product of 3 primes.
Granville and Pomerance conjectured that most 3-Carmichael numbers are imprimitive, i.e.
`lim_{n -> oo} a(n) / A132195(n) = 1`, where A132195(n) is the number of three-prime Carmichael
numbers below `10^n`.

Conventions: a Carmichael number is a composite `m > 1` with `a^(m-1) = 1 (mod m)` for every `a`
coprime to `m`; product of 3 primes means the prime factorization (with multiplicity) has length 3;
`lambda(m)` is the exponent of the unit group of `ZMod m` (the Carmichael function A002322); `g(m)` is
the gcd of `p - 1` over the prime factors `p` of `m`. The ratio is taken in `ℝ` (junk value `0` when
the denominator is `0`, which does not affect the limit).
-/

namespace OMA.S_oeis_a328937

/-- Carmichael numbers (A002997): composite `m > 1` with `a^(m-1) ≡ 1 (mod m)` for all `a` coprime to `m`. -/
def IsCarmichael (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ ∀ a : ℕ, Nat.Coprime a m → a ^ (m - 1) ≡ 1 [MOD m]

/-- 3-Carmichael numbers (A087788): Carmichael numbers that are a product of 3 primes. -/
def IsThreeCarmichael (m : ℕ) : Prop :=
  IsCarmichael m ∧ m.primeFactorsList.length = 3

/-- The Carmichael function `lambda(m)` (A002322): the exponent of the unit group of `ZMod m`. -/
noncomputable def carmichaelLambda (m : ℕ) : ℕ := Monoid.exponent (ZMod m)ˣ

/-- `g(m)`: the gcd of `p - 1` over the prime factors `p` of `m` (A258409). -/
def g (m : ℕ) : ℕ := m.primeFactors.gcd (fun p => p - 1)

/-- Imprimitive numbers (A328935 condition): `g(m) > sqrt(lambda(m))`. -/
def ImprimitiveCond (m : ℕ) : Prop :=
  Real.sqrt (carmichaelLambda m) < (g m : ℝ)

/-- A132195(n): the number of three-prime Carmichael numbers below `10^n`. -/
noncomputable def threeCount (n : ℕ) : ℕ := {m : ℕ | m < 10 ^ n ∧ IsThreeCarmichael m}.ncard

/-- A328937(n): the number of imprimitive 3-Carmichael numbers below `10^n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {m : ℕ | m < 10 ^ n ∧ IsThreeCarmichael m ∧ ImprimitiveCond m}.ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (threeCount n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a328937
