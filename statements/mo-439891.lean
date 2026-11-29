import Mathlib

/-!
# Uniqueness of a second order linear ode

Source: https://mathoverflow.net/questions/439891
Credit: @xor2k

The question (MathOverflow 439891) reads:
  I am currently confronted with the following equation
  $$ 0=w''(t)(t^2-t)+w'(t)((2n-1)t^2-n)+w(t)(n-1)^2t $$
  for $t\in(-1,1)$. So $w:(-1,1)\rightarrow\mathbb{R}$. The following assumption is also in
  force, $w(t)\in C^{2}(-1,1)$
  I would like to prove that the solution to the above problem is unique (w=0). [...]
  Edit: I apologise for not having added the following. n is an integer greater than or equal
  to 2.

What is stated: the claim the asker wants to prove, exactly as posed: for every integer `n ≥ 2`,
every `C^2` function `w` on `(-1, 1)` that satisfies the equation at every `t` of `(-1, 1)` is
identically zero on `(-1, 1)`. The question imposes no boundary or initial condition, and none is
added here. (The claim as posed is false: the point `0` is a regular singular point with
exponents `0` and `1 - n`, and the exponent `0` gives a nonzero power series solution. The proof
file is a disproof with `n = 2`.)

Reading choices:
* `n` is a natural number with `2 ≤ n` (an integer greater than or equal to 2), cast to the reals
  in the coefficients `(2n-1)t^2 - n` and `(n-1)^2 t`.
* `w` is a function on the whole real line of which only the values on `(-1, 1)` matter:
  `ContDiffOn ℝ 2 w (Set.Ioo (-1) 1)` is the usual notion of a `C^2` function on the open
  interval, and at points of the open interval `deriv w` and `deriv (deriv w)` are the first
  and second derivative of `w` and depend only on the values of `w` on the interval.
* The equation is required at every `t` in `(-1, 1)`, including `t = 0` where the coefficient of
  `w''` vanishes, as the question writes it.
* the solution is unique (w=0): `w t = 0` for all `t` in `(-1, 1)`.
* The claim is for all `n ≥ 2` at once, so it fails as soon as it fails for one such `n`.
-/

namespace OMA.S_mo_439891

/-- For every integer `n ≥ 2`, the only `C^2` function `w` on `(-1, 1)` with
`0 = w''(t) (t^2 - t) + w'(t) ((2n - 1) t^2 - n) + w(t) (n - 1)^2 t` for all `t` in `(-1, 1)`
is `w = 0`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ w : ℝ → ℝ, ContDiffOn ℝ 2 w (Set.Ioo (-1 : ℝ) 1) →
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        0 = deriv (deriv w) t * (t ^ 2 - t) + deriv w t * ((2 * (n : ℝ) - 1) * t ^ 2 - (n : ℝ))
          + w t * ((n : ℝ) - 1) ^ 2 * t) →
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1, w t = 0 := by
  sorry

end OMA.S_mo_439891
