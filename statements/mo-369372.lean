import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# When is the periodisation of a function continuous?

Source: https://mathoverflow.net/questions/369372 (MatthieuMeo, 17 August 2020)

Credit: @yhay81

For a continuous `f : ℝ → ℝ` and `T > 0`, the `T`-periodisation is
`f_T t = ∑_{n ∈ ℤ} f (t - n T)`. The question asks which `f` (bounded, continuous and vanishing at
infinity) give a continuous `f_T`. The answer on MathOverflow gives the sufficient condition that
`|x|^p |f x|` is bounded for some `p > 1`; this is what is stated here: under that condition the
series defines a continuous function.

The hypothesis that `f` vanishes at infinity is left out, since the decay condition implies it.
The sum is Mathlib's `tsum`; under the hypothesis the series converges absolutely, so this is the
usual sum. No characterisation of all such `f` (a necessary and sufficient condition) is stated.
-/

namespace OMA.S_mo_369372

theorem main :
    ∀ T : ℝ, 0 < T → ∀ f : ℝ → ℝ, Continuous f → ∀ p : ℝ, 1 < p → ∀ C : ℝ,
      (∀ x : ℝ, |x| ^ p * |f x| ≤ C) →
        Continuous (fun t : ℝ => ∑' n : ℤ, f (t - n * T)) := by
  sorry

end OMA.S_mo_369372
