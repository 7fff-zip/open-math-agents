import Mathlib

/-!
# Semi-continuity of the dimension of the null space

Source: https://mathoverflow.net/questions/220010
Credit: @xor2k

The question (MathOverflow 220010) reads:
  Suppose $T_n : X \rightarrow X$ is a sequence of Fredholm operators on a Banach space such that
  $T_k \rightarrow T$ strongly (in the induced operator norm). If $N_k$ and $N$ denote the
  dimensions of the respective null spaces. Is it true that
  $$\limsup_{k\rightarrow \infty}N_k \leq N ?$$
  [...] I have included the Fredholm condition just to ensure that $N_k$ are finite, but I am
  not sure if the full strength is needed.

What is stated: the first question, with convergence in the operator norm, exactly as posed:
the operators `T k` are Fredholm, the limit `S` is an arbitrary bounded operator (the post
assumes the Fredholm property for the `T k` only and says it is there to make the `N k` finite).
The follow-up question (convergence only pointwise, `T k x → T x` for all `x`) has a weaker
hypothesis, so a negative answer to the stated question also answers it; it is not stated
separately. The remark about finite dimensional matrices and the question about compact
operators are not stated.

Reading choices:
* Banach space: a complete normed space `X` over `𝕜`, where `𝕜` is `ℝ` or `ℂ` (any `RCLike`
  field); `main` quantifies over both the field and the space (`X : Type`).
* Operators: bounded linear operators `X →L[𝕜] X`; convergence in the operator norm is
  `Tendsto T atTop (𝓝 S)` for the norm topology of `X →L[𝕜] X`.
* Fredholm: finite dimensional kernel, closed range and finite dimensional cokernel
  `X ⧸ range T` (the closedness of the range is part of the usual definition; for bounded
  operators on Banach spaces it follows from the other two conditions).
* Dimension of the null space: `Module.rank` of the kernel, read in `ℕ∞` (`Cardinal.toENat`),
  so that an infinite dimensional kernel of `S` has dimension `⊤`; the `limsup` is taken in
  `ℕ∞` along `atTop`.
-/

namespace OMA.S_mo_220010

open Filter Topology

/-- A bounded operator is Fredholm: finite dimensional kernel, closed range and finite
dimensional cokernel. -/
def IsFredholm {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.ker (T : X →ₗ[𝕜] X)) ∧
    IsClosed (LinearMap.range (T : X →ₗ[𝕜] X) : Set X) ∧
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range (T : X →ₗ[𝕜] X))

/-- The dimension of the null space of `T`, in `ℕ∞` (`⊤` if it is infinite dimensional). -/
noncomputable def nullity {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) : ℕ∞ :=
  (Module.rank 𝕜 (LinearMap.ker (T : X →ₗ[𝕜] X))).toENat

/-- If Fredholm operators `T k` converge in operator norm to `S`, then
`limsup_k dim ker (T k) ≤ dim ker S`. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : ℕ → X →L[𝕜] X) (S : X →L[𝕜] X),
    (∀ k, IsFredholm (T k)) → Tendsto T atTop (𝓝 S) →
      limsup (fun k => nullity (T k)) atTop ≤ nullity S := by
  sorry

end OMA.S_mo_220010
