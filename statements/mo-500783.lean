import Mathlib

/-!
# sup - inf relation and reflexivity

Source: https://mathoverflow.net/questions/500783
Credit: @xor2k

Text source: the question text was taken from the catalogue copy of the post (the cached full page
was not available); the answers on the page were not available and were not checked.

The question (MathOverflow 500783) reads:
  Let $X$ be a Banach space, $Y \subseteq X$ a closed subspace and $\ell \in X'$. If I assume that
  $X$ is reflexive, I can show that
  $$ \sup \limits_{ y \in Y, \| y \| = 1} |\ell(y)| = \inf_{m \in Y^\perp} \| \ell - m \|_{X'}. $$
  Is the property still true when $X$ is not reflexive?

What is stated: the positive claim as asked, that the identity holds for every Banach space X
(reflexive or not), every closed subspace Y and every continuous linear functional l on X.

Reading choices:
* The scalar field is the reals or the complex numbers (any `RCLike` field); the post does not
  say which, and the statement covers both.
* X is a Banach space (normed space with `CompleteSpace`), Y a closed subspace, as in the post;
  reflexivity is not assumed. (The proof uses neither completeness nor closedness.)
* X' is the continuous dual `X →L[𝕜] 𝕜` with the operator norm; |l(y)| is the norm in 𝕜.
* Y^perp is the annihilator of Y in X': the functionals m with m y = 0 for all y in Y.
* sup and inf are `sSup` and `sInf` of the corresponding sets of reals. For Y = 0 the set on the
  left is empty and `sSup` of it is 0, matching the inf (take m = l), which is the usual
  convention for a supremum of absolute values.

Disclosure: the answers on the page were not available; the result is the standard Hahn-Banach
duality (the norm of the restriction of l to Y equals the distance from l to Y^perp).
-/

namespace OMA.S_mo_500783

universe u v

/-- For a closed subspace Y of a Banach space X and l in X', the norm of l on the unit sphere of Y
equals the distance from l to the annihilator of Y. -/
theorem main :
    ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X] (Y : Submodule 𝕜 X), IsClosed (Y : Set X) → ∀ l : X →L[𝕜] 𝕜,
      sSup ((fun y => ‖l y‖) '' {y : X | y ∈ Y ∧ ‖y‖ = 1}) =
        sInf ((fun m : X →L[𝕜] 𝕜 => ‖l - m‖) '' {m | ∀ y ∈ Y, m y = 0}) := by
  sorry

end OMA.S_mo_500783
