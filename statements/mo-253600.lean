import Mathlib

/-!
# Operator norm of almost mathieu operator

Source: https://mathoverflow.net/questions/253600/operator-norm-of-almost-mathieu-operator
Credit: @xor2k

The question (MathOverflow 253600) reads:
  I was unable to find a simple proof of the far(!) weaker result that the operator norm of
  $$H^{\alpha} u(n) = u(n+1) + u(n-1) + 2  \cos(2\pi (n\alpha)) u(n)$$
  is strictly smaller than $4$ if $\alpha \in (0,1)$. If anybody has a good idea how to show
  this, I would be greatful.

What is stated: for every real `α` with `0 < α < 1` the operator `H^α` of the question, acting
on the Hilbert space `ℓ²(ℤ)` of square-summable complex sequences, has operator norm strictly
smaller than `4`.

Reading choices:
* The space. The question does not name it; the almost Mathieu operator acts on `ℓ²(ℤ)`, here
  `lp (fun _ : ℤ => ℂ) 2` (complex valued sequences indexed by all integers `n`).
* The operator is exactly the formula of the question: `H α u n = u (n+1) + u (n-1) +
  2 cos(2π (n α)) u n` (no coupling constant, no phase).
* Operator norm strictly smaller than `4`: there is a constant `c < 4` such that for every
  `u ∈ ℓ²(ℤ)` the sequence `H α u` again lies in `ℓ²(ℤ)` (it is the coefficient function of
  some `v ∈ ℓ²(ℤ)`) and `‖H α u‖ ≤ c ‖u‖`. This says exactly that `H^α` is a bounded operator on
  `ℓ²(ℤ)` whose operator norm (the least such `c`) is below `4`.

Where it is settled: the only answer on the page (score 2) sketches a proof: write
`H = H_0 + (V - 2)` with `H_0 u (n) = u(n+1) + u(n-1) + 2 u(n)`, and observe that a normalized
test function cannot concentrate on the integers `n` where `n α` is close to `0` modulo `1`;
similarly for the lower bound.
-/

namespace OMA.S_mo_253600

/-- The operator of the question, `(H^α u)(n) = u(n+1) + u(n-1) + 2 cos(2π (n α)) u(n)`,
applied to a sequence `u : ℤ → ℂ`. -/
noncomputable def H (α : ℝ) (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  u (n + 1) + u (n - 1) + 2 * (Real.cos (2 * Real.pi * (n * α)) : ℂ) * u n

/-- For `α ∈ (0,1)` the operator norm of `H^α` on `ℓ²(ℤ)` is strictly smaller than `4`. -/
theorem main :
    ∀ α : ℝ, 0 < α ∧ α < 1 → ∃ c : ℝ, c < 4 ∧ ∀ u : lp (fun _ : ℤ => ℂ) 2,
      ∃ v : lp (fun _ : ℤ => ℂ) 2, ⇑v = H α ⇑u ∧ ‖v‖ ≤ c * ‖u‖ := by
  sorry

end OMA.S_mo_253600
