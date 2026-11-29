import Mathlib

/-!
# Variant form of the gronwall inequality

Source: https://mathoverflow.net/questions/173283/variant-form-of-the-gronwall-inequality
Credit: @xor2k

The question (MathOverflow 173283) reads:
  I know the following statement for gronwall inequality:
  Given $f$ non negative and absolutely continuous on $[0;T]$ and $\phi \in L^1(0;T)$if we have,
  $f' \leq \phi f$ and $f(0)=0$ then $f=0$
  Now is it still true if we have $f'(t) \leq \phi(t) sup_{s \in [0;t]}f(s)$ ?
  In fact I have an inequality that looks like this:
  $f(t) \leq \int_0^t \phi(s)sup_{x \in [0;s]}f(x) ds$ and I was wondering if i could still
  deduce that f is 0

What is stated: the integral form, which is the inequality the asker says they actually have:
if `f ≥ 0` on `[0, T]` and `f(t) ≤ ∫_0^t φ(s) sup_{[0,s]} f ds` for all `t ∈ [0, T]`, then
`f = 0` on `[0, T]`. The answer is yes, and `main` asserts it. The differential form
(`f' ≤ φ · sup f` with `f(0) = 0`, `f` absolutely continuous) is not stated separately: for an
absolutely continuous `f` with `f(0) = 0` it gives the integral form by integrating `f'`, so
it is a consequence of `main`.

Reading choices:
* `f` is assumed continuous on `[0, T]` (the asker's `f` is absolutely continuous, hence
  continuous; continuity makes each `sup_{[0,s]} f` finite) and nonnegative there.
* `φ ∈ L^1(0;T)` is read as `IntegrableOn φ (Icc 0 T)`; `φ` may take both signs.
* `sup_{x ∈ [0;s]} f(x)` is `sSup (f '' Icc 0 s)`, and `∫_0^t` is the interval integral
  `∫ s in (0)..t`.
* The inequality is assumed and the conclusion asserted for every `t` in `[0, T]`.
-/

namespace OMA.S_mo_173283

open MeasureTheory Set

/-- If `0 ≤ f(t) ≤ ∫_0^t φ(s) sup_{[0,s]} f ds` on `[0, T]` with `f` continuous and `φ`
integrable, then `f` vanishes on `[0, T]`. -/
theorem main : ∀ (T : ℝ) (f φ : ℝ → ℝ), ContinuousOn f (Icc 0 T) →
    (∀ t ∈ Icc 0 T, 0 ≤ f t) → IntegrableOn φ (Icc 0 T) →
    (∀ t ∈ Icc 0 T, f t ≤ ∫ s in (0)..t, φ s * sSup (f '' Icc 0 s)) →
    ∀ t ∈ Icc 0 T, f t = 0 := by
  sorry

end OMA.S_mo_173283
