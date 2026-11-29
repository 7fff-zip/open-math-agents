import Mathlib

/-!
# The fundamental in the tensor square of a complex representation of SO(N)

Source: https://mathoverflow.net/questions/144940
Credit: @xor2k

The question (MathOverflow 144940) reads:
  I would like to figure out whether there is an irreducible complex (in the sense
  non-self-conjugate) representation of a group $SO(N)$, $N>2$, whose tensor square contains the
  fundamental representation.
  $SO(N)$ only has complex representations for $N$ even, $N\geq 6$. [...] I am interested only
  in non-projective representations of the orthogonal group.
  [...] Hence a possible example must have $N\geq 8$.

What is stated: the answer NO for every even N > 2, in the stronger form that no irreducible
representation of SO(N) at all (self-conjugate or not) has the fundamental representation in its
tensor square. Reason: -I lies in SO(N) for N even and is central, so it acts on an irreducible V
by +1 or -1 (its +1 eigenspace is invariant), hence trivially on V (x) V, but by -1 on the
fundamental representation; so every equivariant map from the fundamental to V (x) V is zero.

Odd N is not stated. The question itself restricts to even N through its premise that SO(N) has
non-self-conjugate representations only for even N (for odd N every irreducible representation
of SO(N) is self-conjugate, since -1 is in the Weyl group, so the question is vacuous there; this
classical fact is not formalized). The phrase non-self-conjugate is dropped from the hypotheses,
which only makes the statement stronger. The page has no answer post that we could consult.

Conventions:
* SO(N) is `Matrix.specialOrthogonalGroup (Fin N) ℝ`, the real orthogonal N x N matrices of
  determinant 1. A representation is any group homomorphism `ρ` into the linear endomorphisms of a
  complex vector space `V` (no continuity or finite dimension is assumed; this only makes the
  statement stronger, it covers the continuous finite-dimensional representations meant).
  Non-projective: `ρ` is a homomorphism of SO(N) itself, not of Spin(N).
* Irreducible: `V` is nonzero and the only `ρ`-invariant subspaces are `0` and `V`.
* The fundamental representation is the defining one, SO(N) acting on ℂ^N by matrix
  multiplication (`fundamental`).
* The tensor square V (x) V carries `g ↦ ρ g ⊗ ρ g`. It contains the fundamental representation
  if there is a nonzero (equivalently, as the fundamental is irreducible, injective) equivariant
  linear map from ℂ^N to V (x) V; `main` says every equivariant such map is zero.
-/

namespace OMA.S_mo_144940

open scoped TensorProduct

/-- The fundamental (defining) representation of `SO(N)` on `ℂ^N`: a real orthogonal matrix of
determinant one acts on complex column vectors by matrix multiplication. -/
noncomputable def fundamental (N : ℕ) (g : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (v : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.mulVec ((g : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) v

/-- A representation `ρ` of `SO(N)` on a complex vector space `V` is irreducible: `V` is nonzero
and the only subspaces invariant under all `ρ g` are `0` and `V`. -/
def IsIrreducible {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Matrix.specialOrthogonalGroup (Fin N) ℝ →* (V →ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main : ∀ N : ℕ, 2 < N → Even N →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Matrix.specialOrthogonalGroup (Fin N) ℝ →* (V →ₗ[ℂ] V)), IsIrreducible ρ →
      ∀ f : (Fin N → ℂ) →ₗ[ℂ] V ⊗[ℂ] V,
        (∀ g v, f (fundamental N g v) = TensorProduct.map (ρ g) (ρ g) (f v)) → f = 0 := by
  sorry

end OMA.S_mo_144940
