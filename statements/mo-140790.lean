import Mathlib

/-!
# Basis of multivariate polynomials with a specified set of roots

Source: https://mathoverflow.net/questions/140790/basis-of-multivariate-polynomials-with-a-specified-set-of-roots
Credit: @xor2k

The question (MathOverflow 140790) reads:
  I'm studying certain polynomials of 2 complex variables, say x and y. These polynomials have
  roots at the non-negative integers, that is both $x$ and $y$ have to be
  $x,y \in \mathbb{N}$
  simultaneously with the restriction that
  $x+y \leq A$
  for some non-negative integer A. I'd like to know the basis for these polynomials of minimal
  total degree (sum of degrees in $x$ and $y$), up to overal constants. I think this basis is:
  $\left(x \atop n\right)\left(y \atop A+1-n\right)$
  for integer $n$ with $0 \leq n \leq A+1$. The brackets are falling factorials:
  $\left(x \atop n\right) = x (x-1)....(x-n-1)$
  with $\left(x \atop 0\right)\equiv 1$
  At the moment I have only a proof-by-lack-of-imagination argument that this is the full set.
  Of course, I'd also like to know how to generalize to multiple complex variables :)

What is stated: the conjectured basis claim for every non-negative integer `A`, in three parts:
(1) a nonzero polynomial vanishing at all the points has total degree at least `A + 1` (so the
minimal total degree is `A + 1`, which the products below attain); (2) the polynomials of total
degree at most `A + 1` vanishing at all the points are exactly the complex linear combinations of
the `A + 2` products; (3) these products are linearly independent. The question about more than
two variables is open-ended and not stated.

Where it is settled: the cached page has no answer post.

Conventions:
* Polynomials are `MvPolynomial (Fin 2) ℂ`; the variable `x` is `X 0` and `y` is `X 1`.
* The point set is all `(x, y)` with `x, y` natural numbers (non-negative integers, `0` included)
  and `x + y ≤ A`; a polynomial vanishes there when its evaluation at `![x, y]` is `0`.
* The falling factorial with `n` factors is `x (x - 1) ... (x - n + 1)`, the product over
  `k < n` of `x - k` (the question writes the last factor as `x - n - 1`, an evident typo for
  `x - n + 1`: the usual falling factorial, with value `1` for `n = 0` as the question says).
* Total degree is `MvPolynomial.totalDegree`; the products are indexed by `n : Fin (A + 2)`,
  that is `0 ≤ n ≤ A + 1`.
-/

namespace OMA.S_mo_140790

open MvPolynomial

/-- The falling factorial with `n` factors in the variable `X i`: the product over `k < n` of
`X i - k`. -/
noncomputable def fallingFactorial (i : Fin 2) (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∏ k ∈ Finset.range n, (X i - C (k : ℂ))

/-- The proposed basis element `x (x-1) ... (x-n+1) * y (y-1) ... (y-(A+1-n)+1)`. -/
noncomputable def basisElt (A : ℕ) (n : Fin (A + 2)) : MvPolynomial (Fin 2) ℂ :=
  fallingFactorial 0 n * fallingFactorial 1 (A + 1 - n)

/-- `p` vanishes at every point `(x, y)` with `x, y` natural numbers and `x + y ≤ A`. -/
def VanishesOn (A : ℕ) (p : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ x y : ℕ, x + y ≤ A → eval ![(x : ℂ), (y : ℂ)] p = 0

/-- For every `A`: nonzero vanishing polynomials have total degree at least `A + 1`; the
vanishing polynomials of total degree at most `A + 1` are exactly the span of the products of
falling factorials; and these products are linearly independent. -/
theorem main :
    ∀ A : ℕ,
      (∀ p : MvPolynomial (Fin 2) ℂ, VanishesOn A p → p ≠ 0 → A + 1 ≤ p.totalDegree) ∧
      {p : MvPolynomial (Fin 2) ℂ | p.totalDegree ≤ A + 1 ∧ VanishesOn A p} =
        (Submodule.span ℂ (Set.range (basisElt A)) : Set (MvPolynomial (Fin 2) ℂ)) ∧
      LinearIndependent ℂ (basisElt A) := by
  sorry

end OMA.S_mo_140790
