import Mathlib

/-!
# If a derivative is defined everywhere and $\pm1$ almost everywhere, is it constant?

Source: https://mathoverflow.net/questions/436591
Credit: @xor2k

The question (MathOverflow 436591) reads:
  Let $f:\mathbb{R}\to\mathbb{R}$ be a differentiable function such that the set
  $A:=\{x\in\mathbb{R};f'(x)\not\in\{1,-1\}\}$ has measure $0$. Does this imply that $f'$ is
  constant?

What is stated: the answer YES, as the implication itself, for every such `f`. (The question's
own edit says that the result follows from an answer to another question and that a paper was
devoted to it; no answer text was available when this was formalized. The claim is an instance of
the Denjoy-Clarkson property of derivatives.)

Reading choices:
* differentiable function: differentiable at every point of the real line (`Differentiable ℝ f`),
  as the title says (a derivative defined everywhere). No continuity or boundedness of `f'` is
  assumed. With differentiability only almost everywhere the answer would be no (absolute value);
  that is not what the question poses.
* `f'` is `deriv f`; since `f` is differentiable everywhere, `deriv f x` is the derivative at
  every `x` (the junk value `0` of `deriv` at points of non-differentiability never occurs).
* has measure 0: the set `A` is null for Lebesgue measure on the real line
  (`MeasureTheory.volume`). The set is automatically measurable because `deriv f` is measurable,
  and for a measurable set `volume A = 0` is the usual notion.
* `f'` is constant: there is a real `c` with `f'(x) = c` for all `x` (then `c` is `1` or `-1`,
  which is not part of the statement).
-/

namespace OMA.S_mo_436591

/-- If `f : ℝ → ℝ` is differentiable everywhere and the set of points where `f'` is neither `1`
nor `-1` is Lebesgue null, then `f'` is constant. -/
theorem main :
    ∀ f : ℝ → ℝ, Differentiable ℝ f →
      MeasureTheory.volume {x : ℝ | deriv f x ∉ ({1, -1} : Set ℝ)} = 0 →
      ∃ c : ℝ, ∀ x : ℝ, deriv f x = c := by
  sorry

end OMA.S_mo_436591
