import Mathlib

/-!
# OEIS A185007: Ramanujan primes R_(4,3)(n)

Source: https://oeis.org/A185007
Credit: Sudharsan Rajendiran

A185007(n) (offset 1) is the smallest number such that if `x ≥ a(n)`, then
`pi_(4,3)(x) - pi_(4,3)(x/2) ≥ n`, where `pi_(4,3)(x)` counts the primes `≡ 3 (mod 4)` up to `x`.
A104272(n) is the `n`-th Ramanujan prime: the smallest number such that if `x ≥ A104272(n)`, then
`pi(x) - pi(x/2) ≥ n`. V. Shevelev and P. J. C. Moses conjectured (Dec 2012) that
`A185007(n) ≤ A104272(3n)` for all `n ≥ 1`. We state exactly this.

Conventions: `pi(x) - pi(x/2)` is the number of primes `p` with `x/2 < p ≤ x`, i.e. `p ≤ x` and
`x < 2p`. Although `x` ranges over reals in the definition, this count is constant on every
interval `[m, m+1)` with `m` a natural number (it only changes when `x` passes a prime `p` or a number
`2p`), so it suffices to quantify over natural `x`, and the least threshold is a natural number,
taken as `sInf` of the set of valid natural thresholds.
-/

namespace OMA.S_oeis_a185007

/-- The number of primes `p` with `x/2 < p ≤ x` satisfying the extra condition `P p`. -/
def cnt (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : ℕ :=
  ((Finset.Iic x).filter fun p => p.Prime ∧ x < 2 * p ∧ P p).card

/-- A104272(n): the `n`-th Ramanujan prime, the least `a` with `pi(x) - pi(x/2) ≥ n` for all
`x ≥ a`. -/
noncomputable def ramanujan (n : ℕ) : ℕ :=
  sInf {a : ℕ | ∀ x, a ≤ x → n ≤ cnt (fun _ => True) x}

/-- A185007(n): the least `a` with `pi_(4,3)(x) - pi_(4,3)(x/2) ≥ n` for all `x ≥ a`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {b : ℕ | ∀ x, b ≤ x → n ≤ cnt (fun p => p % 4 = 3) x}

/-- Conjecture (Shevelev and Moses): `A185007(n) ≤ A104272(3n)` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ ramanujan (3 * n) := by
  sorry

end OMA.S_oeis_a185007
