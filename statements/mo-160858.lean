import Mathlib

/-!
# Factorisation of a biquadratic polynomial modulo a prime power

Source: https://mathoverflow.net/questions/160858
Credit: @koolkao

## The problem (as the source states it)

Let $u,v\in\mathbb{Z},$ and let $f=X^4+uX^2+v.$ Let $p$ be a prime number, and let $r\geq 1.$

In a paper I'm reading, one can find the following result.

Proposition. If $f$ is reducible modulo $p^r,$ then it is the product of two monic polynomials of
$\mathbb{Z}/p^r[X]$ of degree $2$.

[...]

Question. Am I missing something obvious? Is the proposition true (I believe so...)? Does somebody
have some arguments to fill the gap, or a complete proof?

## Formalization notes

* `f` is taken in `(ZMod (p ^ r))[X]`, with the integers `u`, `v` cast into `ZMod (p ^ r)` (”modulo
  `p^r`”). `p` is a natural number with `p.Prime`, and `1 ≤ r`.
* “Reducible” is read as `¬ Irreducible f` (Mathlib's `Irreducible`: not a unit, and any
  factorization `f = g * h` has `g` or `h` a unit). Since `f` is monic of degree 4 it is not a unit
  of `(ZMod (p ^ r))[X]`, so `¬ Irreducible f` says exactly that `f = g * h` with `g` and `h` both
  non-units. This is the notion the asker uses in the accepted self-answer (”if `f = gh` where
  `g, h` are both non units“). The other possible reading, ”`f = g * h` with `g`, `h` of positive
  degree”, is not the intended one: in `(ZMod (p ^ r))[X]` every `f` has such a factorization with
  a unit factor (e.g. `g = 1 + pX`, a unit), so under that reading every `f` would be “reducible”
  and the proposition would fail (e.g. for `f` irreducible modulo `p`).
* The conclusion is: `f = g * h` with `g`, `h` monic of `natDegree` 2.
* The source asks whether the proposition is true; it is (the asker's self-answer), so `main`
  states the proposition.
-/

namespace OMA.S_mo_160858

open Polynomial

/-- The proposition holds for every prime `p`, every `r ≥ 1` and all integers `u`, `v`. -/
theorem main : ∀ (p r : ℕ), p.Prime → 1 ≤ r → ∀ (u v : ℤ),
    ¬ Irreducible (X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r))) →
    ∃ g h : (ZMod (p ^ r))[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r)) = g * h := by
  sorry

end OMA.S_mo_160858
