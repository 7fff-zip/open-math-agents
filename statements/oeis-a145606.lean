import Mathlib

/-!
# OEIS A145606: Largest x with x and x+1 prime(n)-smooth but not prime(n-1)-smooth

Source: https://oeis.org/A145606
Credit: Sudharsan Rajendiran

A145606(n) is the largest `x` such that `x` and `x + 1` are both `prime(n)`-smooth but the pair is
not `prime(n-1)`-smooth (that is, not both of `x`, `x + 1` are `prime(n-1)`-smooth; e.g.
`a(2) = 8` with `8 = 2^3`, `9 = 3^2`). Lucas A. Brown noted (Sep 20 2020) that an effective abc
conjecture (`c < rad(abc)^2`) would imply that `a(29), ..., a(33)` are
90550606380841216610, 205142063213188103639, 53234795127882729824, 4114304445616636016031,
124225935845233319439173. We state this implication.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; `m` is `P`-smooth iff
`m ∈ Nat.smoothNumbers (P + 1)` (nonzero with all prime factors at most `P`); the largest `x` is
the `sSup` of the (finite, by Størmer) set; only `n ≥ 2` is used. The effective abc conjecture is:
for all coprime positive `a`, `b` with `a + b = c`, `c < rad(a b c)^2`.
-/

namespace OMA.S_oeis_a145606

/-- The `n`-th prime, `P 1 = 2`. -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The radical of `m`: the product of its distinct prime factors. -/
def rad (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors, q

/-- The effective abc conjecture `c < rad(abc)^2`. -/
def EffectiveABC : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → c < rad (a * b * c) ^ 2

/-- A145606(n) for `n ≥ 2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {x : ℕ | x ∈ Nat.smoothNumbers (P n + 1) ∧ x + 1 ∈ Nat.smoothNumbers (P n + 1) ∧
    ¬ (x ∈ Nat.smoothNumbers (P (n - 1) + 1) ∧ x + 1 ∈ Nat.smoothNumbers (P (n - 1) + 1))}

theorem main :
    EffectiveABC →
      a 29 = 90550606380841216610 ∧ a 30 = 205142063213188103639 ∧
        a 31 = 53234795127882729824 ∧ a 32 = 4114304445616636016031 ∧
          a 33 = 124225935845233319439173 := by
  sorry

end OMA.S_oeis_a145606
