import Mathlib

/-!
# Iterated projections in Hilbert spaces

Source: https://mathoverflow.net/questions/147410
Credit: @xor2k

The question (MathOverflow 147410) reads:
  Let E be an Hilbert space and F, G two subspaces such that F ∩ G = {0}. Let (x_n) be the
  sequence of iterated orthogonal projections: x_0 ∈ F, x_1 is the orthogonal projection of
  x_0 on G, x_2 the orthogonal projection of x_1 on F and so on... We can suppose that
  ||x_0|| = 1.
  Does (x_n) always have 0 as limit? This is true if E is of finite dimension. What about
  infinite dimension?

What is stated: the answer YES (in norm, for every Hilbert space E), a special case of the
alternating projection theorem of von Neumann.

Conventions and reading choices:
* E is a Hilbert space over `𝕜 = ℝ` or `ℂ` (any `RCLike 𝕜`): an inner product space that is
  complete. Its dimension is arbitrary.
* F and G are subspaces on which orthogonal projections exist (`HasOrthogonalProjection`,
  which in a complete space holds exactly for the closed subspaces); the orthogonal
  projection on `K`, as a map `E → E`, is `K.starProjection`. `F ∩ G = {0}` is `F ⊓ G = ⊥`.
* The sequence: `x 0 ∈ F`, and for every `k`, `x (2k+1)` is the projection of `x (2k)` on G
  and `x (2k+2)` the projection of `x (2k+1)` on F.
* The normalization `‖x 0‖ = 1` is optional in the question (We can suppose) and is not
  imposed; the limit is meant in the norm of E (`Tendsto x atTop (𝓝 0)`).
-/

namespace OMA.S_mo_147410

open Filter Topology

/-- Alternating orthogonal projections between two subspaces with trivial intersection
tend to `0`. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [CompleteSpace E] (F G : Submodule 𝕜 E) [F.HasOrthogonalProjection]
      [G.HasOrthogonalProjection], F ⊓ G = ⊥ →
      ∀ x : ℕ → E, x 0 ∈ F →
        (∀ k, x (2 * k + 1) = G.starProjection (x (2 * k)) ∧
          x (2 * k + 2) = F.starProjection (x (2 * k + 1))) →
        Tendsto x atTop (𝓝 0) := by
  sorry

end OMA.S_mo_147410
