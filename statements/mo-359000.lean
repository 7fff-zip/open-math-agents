import Mathlib

/-!
# Isomorphism of certain irreducible representations over finite fields

Source: https://mathoverflow.net/questions/359000
Credit: @xor2k

The question (MathOverflow 359000) reads:
  We are given a faithful representation of a cyclic group of order 5
  $\rho: C_5=G \rightarrow End_{\mathbb{F}_3}(V) $ with $dim_{\mathbb{F}_3}V=8$ as vector space.
  It is also known that $V=U\oplus W$ as $\mathbb{F}_3[G]$-modules with dimension 4 as
  $\mathbb{F}_3$-vector spaces. Both $U$ and $W$ are irreducible representations, hence
  correspond to simple $\mathbb{F}_3[G]$-modules. We also know that $V$ posses a symplectic
  structure and that $G$ preserves the said structure, hence $G$ acts as a matrix
  $M\oplus (M^{-1})^T$. Furthermore, the set of their eigenvalues coincide.
  Now my question is: are these two representations isomorphic? or equivalently are
  $\mathbb{F}_3[G]$-modules isomorphic?

What is stated: the answer YES, in the stronger form that ANY two irreducible 4-dimensional
representations of C_5 over F_3 are isomorphic. The further data of the post (V = U ⊕ W is
faithful, the symplectic structure, the form M ⊕ (M^{-1})^T, the coinciding eigenvalues) are
not needed and are dropped as hypotheses; dropping hypotheses only makes `main` stronger.
(Reason: x^5 - 1 = (x - 1)(x^4 + x^3 + x^2 + x + 1) over F_3 and the second factor is
irreducible since 3 has order 4 modulo 5, so the generator of an irreducible 4-dimensional
representation satisfies x^4 + x^3 + x^2 + x + 1 and the module is a cyclic module
isomorphic to F_3[x]/(x^4 + x^3 + x^2 + x + 1).)

Conventions:
* A representation of C_5 = <g> on a 4-dimensional F_3-vector space is given, after choosing
  a basis, by the matrix M of g, a 4 x 4 matrix over `ZMod 3` with M^5 = 1 (any such matrix
  defines a representation, faithful or not).
* Irreducible (`IrreducibleRep M`): the only subspaces of F_3^4 stable under M are 0 and
  F_3^4 (stability under g implies stability under all of G).
* Two such representations M, N are isomorphic iff there is an invertible matrix P (an
  F_3-linear isomorphism) with P * M = N * P, i.e. P intertwines the actions of g.
-/

namespace OMA.S_mo_359000

open Matrix

/-- The representation of `C_5` on `F_3^4` in which the generator acts by `M` is irreducible:
the only `M`-stable subspaces are `0` and the whole space. -/
def IrreducibleRep (M : Matrix (Fin 4) (Fin 4) (ZMod 3)) : Prop :=
  ∀ W : Submodule (ZMod 3) (Fin 4 → ZMod 3), (∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Any two irreducible 4-dimensional representations of `C_5` over `F_3` are isomorphic. -/
theorem main : ∀ M N : Matrix (Fin 4) (Fin 4) (ZMod 3), M ^ 5 = 1 → N ^ 5 = 1 →
    IrreducibleRep M → IrreducibleRep N →
    ∃ P : Matrix (Fin 4) (Fin 4) (ZMod 3), IsUnit P ∧ P * M = N * P := by
  sorry

end OMA.S_mo_359000
