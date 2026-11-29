import Mathlib

/-!
# Explicitly generating 1 in an ideal without prime support

Source: https://mathoverflow.net/questions/87290
Credit: @xor2k

The question (MathOverflow 87290) reads:
  Let $R$ be a unital commutative ring, and let $a,b_1,b_2\in R$. [...]
  Lemma. If $Ra+Rb_1=R$ and $Ra+Rb_2=R$, then $Ra+Rb_1b_2=R$. [...]
  My question is; given $f_1,f_2,g_1,g_2\in R$ such that
  $$ f_1a+g_1b_1=1= f_2a+g_2b_2$$
  can you construct $f,g\in R$ such that
  $$ fa+gb_1b_2=1?$$
  I'm willing to be fairly lax in my standards for a 'construction', in that it doesn't have
  to be a closed formula. I just don't want it to use an embedding in a hypothetical prime
  ideal.

What is stated: the commutative question, read as asking for a uniform construction of `f` and
`g` from the data. A construction is formalized as a pair of polynomials `F`, `G` with integer
coefficients in seven variables, standing for `a, b₁, b₂, f₁, g₁, f₂, g₂` (in this order), such
that in EVERY commutative ring, for all elements satisfying the two hypotheses, the values
`f = F(a, b₁, b₂, f₁, g₁, f₂, g₂)` and `g = G(a, b₁, b₂, f₁, g₁, f₂, g₂)` satisfy
`f a + g b₁ b₂ = 1`. This is stronger than the mere existence of `f, g` in each ring (which is
the lemma quoted in the post): the same formulas must work in all commutative rings, so they
cannot depend on prime ideals of a particular ring. The non-commutative quasi-commuting
variant in the section on the motivation of the post is not stated.

Reading choices:
* Commutative rings: `R : Type` with `[CommRing R]` (unital by definition in Mathlib).
* Variables of the polynomials: index `0 ↦ a`, `1 ↦ b₁`, `2 ↦ b₂`, `3 ↦ f₁`, `4 ↦ g₁`,
  `5 ↦ f₂`, `6 ↦ g₂`; evaluation is `MvPolynomial.aeval`.
-/

namespace OMA.S_mo_87290

/-- There are universal integer polynomial formulas `F`, `G` in `a, b₁, b₂, f₁, g₁, f₂, g₂`
such that, whenever `f₁ a + g₁ b₁ = 1 = f₂ a + g₂ b₂` in a commutative ring, the elements
`f = F(...)` and `g = G(...)` satisfy `f a + g b₁ b₂ = 1`. -/
theorem main : ∃ F G : MvPolynomial (Fin 7) ℤ,
    ∀ (R : Type) [CommRing R] (a b₁ b₂ f₁ g₁ f₂ g₂ : R),
      f₁ * a + g₁ * b₁ = 1 → f₂ * a + g₂ * b₂ = 1 →
        MvPolynomial.aeval ![a, b₁, b₂, f₁, g₁, f₂, g₂] F * a +
          MvPolynomial.aeval ![a, b₁, b₂, f₁, g₁, f₂, g₂] G * (b₁ * b₂) = 1 := by
  sorry

end OMA.S_mo_87290
