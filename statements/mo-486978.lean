import Mathlib

/-!
# Vector addition on ℝ² without the continuity assumption

Source: https://mathoverflow.net/questions/486978
Credit: @ivillar

Status: open question (MathOverflow, Jack M, 2025-01-31).

Suppose we have an operation $\oplus$ on $\mathbb R^2$ satisfying:
(1) $\oplus$ together with the standard scalar multiplication forms a vector space structure on
$\mathbb R^2$;
(2) $\oplus$ is equivariant under rotations and flips through the origin, so if $T$ is an
orthogonal linear transform, $T(u\oplus v)=Tu\oplus Tv$;
(3) $\oplus$ is continuous with respect to the standard topology.
These axioms imply that $\oplus$ is the standard vector addition. The question asks: can we
drop assumption (3)? Is there a non-continuous operation satisfying (1) and (2), but not equal
to standard addition?

`main` states that the answer is yes: some operation satisfying (1) and (2) is not the standard
addition. A disproof shows that (1) and (2) alone force $\oplus$ to be the standard addition.

Formalization notes:
* $\mathbb R^2$ is modelled as `ℂ`, viewed as a real inner product space (it is isometric to
  `EuclideanSpace ℝ (Fin 2)`); the orthogonal linear transforms of $\mathbb R^2$ are the real
  linear isometric equivalences `ℂ ≃ₗᵢ[ℝ] ℂ`, and the standard scalar multiplication is `r • u`
  for `r : ℝ`.
* (1) is spelled out as the vector space axioms for `add` with this fixed scalar
  multiplication: `add` is associative and commutative, has a neutral element and inverses, and
  both distributive laws hold. The remaining axioms `1 • u = u` and `(r * s) • u = r • (s • u)`
  do not involve `add` and hold for the standard scalar multiplication.
* The answer is about the existence of such an operation; no continuity or measurability is
  required of it.
-/

namespace OMA.S_mo_486978

/-- `add`, together with the standard real scalar multiplication of `ℂ ≅ ℝ²`, satisfies the
vector space axioms. -/
def IsVectorSpaceAdd (add : ℂ → ℂ → ℂ) : Prop :=
  (∀ u v w, add (add u v) w = add u (add v w)) ∧
  (∀ u v, add u v = add v u) ∧
  (∃ z, (∀ u, add z u = u) ∧ ∀ u, ∃ u', add u u' = z) ∧
  (∀ (r : ℝ) (u v : ℂ), r • add u v = add (r • u) (r • v)) ∧
  (∀ (r s : ℝ) (u : ℂ), (r + s) • u = add (r • u) (s • u))

theorem main : ∃ add : ℂ → ℂ → ℂ, IsVectorSpaceAdd add ∧
    (∀ T : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ u v, T (add u v) = add (T u) (T v)) ∧
    add ≠ fun u v => u + v := by
  sorry

end OMA.S_mo_486978
