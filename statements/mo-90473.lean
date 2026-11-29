import Mathlib

/-!
# Uniform bit generator: the inner product mod 2

Source: https://mathoverflow.net/questions/90473
Credit: @xor2k

The question (John, MathOverflow 90473, 7 March 2012) reads:
  A uniform bit generator is a function f:{0,1}^n x {0,1}^n -> {0,1} such that given two
  inputs which are uniformly distributed over a large domain, outputs a bit which is close
  to uniform.
  Mathematically: for two sets A,B subset of {0,1}^n such that |A||B| >= (2^n)/(eps^2) the
  following holds: E[(-1)^{f(x,y)}] <= eps, when E is the expectation when x,y get values at
  A,B respectively.
  I am required to show that f(x,y)=<x,y> is a uniformal bit generator.

What is stated: for f(x,y) = <x,y> (the inner product mod 2), every n, every real eps > 0
and all sets A, B of vectors in {0,1}^n with |A||B| >= 2^n/eps^2, the expectation of
(-1)^<x,y> over x uniform in A and y uniform in B (independently) is at most eps.

Reading choices:
* {0,1}^n is `Fin n → ZMod 2`, and <x,y> is the bit sum over i of x_i y_i computed in ZMod 2
  (the output bit of f); (-1)^<x,y> is (-1) raised to the value 0 or 1 of that bit, in ℝ.
* eps is a real number with eps > 0 (for eps <= 0 the hypothesis 2^n/eps^2 is meaningless).
* x and y are independent and uniform on A and B, so the expectation is the double sum over
  A and B divided by |A||B|. A and B are finite sets (Finsets); they are automatically
  nonempty, since the hypothesis forces |A||B| >= 2^n/eps^2 > 0.
* The inequality is stated exactly as in the post (E <= eps, without absolute value).

Numeric check: for n <= 5 and 15000 random pairs A, B, the expectation never exceeded
sqrt(2^n/(|A||B|)), and that bound is attained.

Disclosure: the only answer on the page (90519, by Suvrit) points to randomness extractors and
does not settle the claim.
-/

namespace OMA.S_mo_90473

/-- The inner product of two bit vectors, as a bit (computed in ZMod 2). -/
def ip {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

/-- The expectation of (-1)^<x,y> for x uniform in A and y uniform in B. -/
noncomputable def bias {n : ℕ} (A B : Finset (Fin n → ZMod 2)) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ B, (-1 : ℝ) ^ (ip x y).val) / ((A.card : ℝ) * (B.card : ℝ))

/-- The inner product mod 2 is a uniform bit generator in the sense of the post. -/
theorem main : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ (A B : Finset (Fin n → ZMod 2)),
    (2 : ℝ) ^ n / ε ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) → bias A B ≤ ε := by
  sorry

end OMA.S_mo_90473
