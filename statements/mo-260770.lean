import Mathlib

/-!
# Convergence of probability generating function implies convergence in distribution

Source: https://mathoverflow.net/questions/260770
Credit: @xor2k

The question (MathOverflow 260770) reads:
  Let $\{X_n\}_{n\in \mathbb{N}}$ be a sequence of nonnegative discrete random variables, and $X$ be
  a nonnegative discrete random variable. The probability generating function
  $\psi_X(z)=\sum_{k=0}^\infty z^k \mathbb{P}(X=k)$ is convergent when $z \leq 1$.
  Now assume that $\psi_{X_n}(z) \to \psi_X(z)$ for all $z\leq 1$. Does this implies that
  $X_n\to X$ in distribution?
  [...]
  Does this mean that $X_n$ may not converge to $X$ even if the PGF converges?

What is stated: the answer yes to the first question (and so no to the second): if the
generating functions converge for all `z` in `[0, 1]`, then `X_n` converges to `X` in
distribution.

Conventions and reading choices:
* A nonnegative discrete random variable with a probability generating function takes values in
  `{0, 1, 2, ...}`; convergence in distribution depends only on the laws, so each random variable
  is represented by its law `p : ℕ → ℝ`, `p k = P(X = k)`, with `p k ≥ 0` and `∑ p k = 1`
  (`IsLaw`). `p n` is the law of `X_n` and `q` the law of `X`.
* `pgf p z = ∑' k, z ^ k * p k` is `ψ(z)`.
* The hypothesis is used only for `0 ≤ z ≤ 1`: the series diverges for `z < -1`, so for all
  `z ≤ 1` cannot be meant literally, and a hypothesis on the subinterval `[0, 1]` (contained in
  every reasonable reading, `[0, 1]` or `[-1, 1]`) gives the strongest form of the statement.
* Convergence in distribution of variables with values in `{0, 1, 2, ...}`: the distribution
  functions converge at every continuity point of the limit; these are the non-integers, and
  `P(X ≤ x) = P(X ≤ k)` for `k ≤ x < k + 1`, so this is the convergence of
  `P(X_n ≤ k) = ∑_{j ≤ k} p n j` to `P(X ≤ k)` for every `k ∈ ℕ`, which is what `main` states.
-/

open Filter Topology

namespace OMA.S_mo_260770

/-- The probability generating function `ψ(z) = ∑_k z^k P(X = k)` of the law `p`. -/
noncomputable def pgf (p : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, z ^ k * p k

/-- `p` is the law of a random variable with values in `{0, 1, 2, ...}`. -/
def IsLaw (p : ℕ → ℝ) : Prop := (∀ k, 0 ≤ p k) ∧ HasSum p 1

/-- If the generating functions of `X_n` converge to that of `X` on `[0, 1]`, then
`P(X_n ≤ k) → P(X ≤ k)` for every `k`, that is, `X_n → X` in distribution. -/
theorem main : ∀ (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ), (∀ n, IsLaw (p n)) → IsLaw q →
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → Tendsto (fun n => pgf (p n) z) atTop (𝓝 (pgf q z))) →
    ∀ k : ℕ, Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), p n j) atTop
      (𝓝 (∑ j ∈ Finset.range (k + 1), q j)) := by
  sorry

end OMA.S_mo_260770
