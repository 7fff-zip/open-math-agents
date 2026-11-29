import Mathlib

/-!
# Scaling of distributions

Source: https://mathoverflow.net/questions/228521/scaling-of-distributions
Credit: @xor2k

The question (MathOverflow 228521) reads:
  Suppose we have a sequence of L^1(R) functions p_epsilon with ||p_epsilon||_{L^1} <= 1 for
  all n. Suppose we know that p_epsilon -> 0 in distributions. Is it obvious that
  epsilon p_epsilon(epsilon x) -> 0 in distributions as epsilon -> 0 as well? It seems that
  oscillation and concentration are both not possible for epsilon p_epsilon(epsilon x).

What is stated: the implication asked about, for every such family, as a proposition `main`.
The only answer on the page (score 1) says that this is wrong and gives a counterexample, so
`main` is expected to be false.

Conventions and reading choices:
* The family is indexed by a real parameter epsilon, and limits are taken as epsilon -> 0
  from above (the filter `𝓝[>] 0`); only epsilon > 0 matters. The phrase 'for all n' of the
  question is read as 'for all epsilon'.
* p_epsilon in L^1(R) with ||p_epsilon||_{L^1} <= 1: `p ε` is Lebesgue integrable on ℝ and
  the integral of `|p ε x|` is at most 1, for every epsilon > 0.
* Convergence to 0 in distributions: for every test function psi, that is, every smooth
  (`ContDiff ℝ (⊤ : ℕ∞)`) real function with compact support, the pairing
  `∫ x, q ε x * ψ x` tends to 0 as epsilon -> 0 from above.
* The rescaled family is `fun ε x => ε * p ε (ε * x)`.
* Real-valued functions are used; the counterexample of the page is real-valued, so this
  does not change the answer.
-/

namespace OMA.S_mo_228521

open MeasureTheory Filter Topology

/-- The family `q ε` tends to `0` in the sense of distributions as `ε → 0⁺`. -/
def TendsToZeroInDistributions (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    Tendsto (fun ε => ∫ x, q ε x * ψ x) (𝓝[>] 0) (𝓝 0)

/-- The implication asked about: if `p ε` is in `L¹(ℝ)` with norm at most `1` and `p ε → 0` in
distributions, then `ε p ε (ε x) → 0` in distributions as `ε → 0⁺`. -/
theorem main : ∀ p : ℝ → ℝ → ℝ,
    (∀ ε > 0, Integrable (p ε)) → (∀ ε > 0, ∫ x, |p ε x| ≤ 1) →
    TendsToZeroInDistributions p →
    TendsToZeroInDistributions (fun ε x => ε * p ε (ε * x)) := by
  sorry

end OMA.S_mo_228521
