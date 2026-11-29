import Mathlib

/-!
# Determine a sign of the limit of a certain integral

Source: https://mathoverflow.net/questions/226362
Credit: @koolkao

## The problem (as the source states it)

Let $a\in(0,1)$ be a given constant and $(x_{\varepsilon},y_{\varepsilon})\in[0,a)\times[0,a)$ be
a given sequence such that $(x_{\varepsilon},y_{\varepsilon})\to(a,a)$ as $\varepsilon\to0$.
Assume that $f,g:[0,1]\times[0,1]\to\mathbb{R}$ are continuous functions satisfying the following
conditions:
(1) $f(a,z)>g(a,z)$ for all $z\in[0,a)$, (2) $f(a,a)=g(a,a)$.
Then, what I want to know is a sign of $\lim_{\varepsilon\to0}I(\varepsilon)$, where
$$
I(\varepsilon):=\int_{0}^{x_{\varepsilon}-\varepsilon}\frac{f(x_{\varepsilon},z)}{(x_{\varepsilon}-z)^{3/2}}dz
-\int_{0}^{y_{\varepsilon}-\varepsilon}\frac{g(y_{\varepsilon},z)}{(y_{\varepsilon}-z)^{3/2}}dz.
$$
Formally, we know $I(0)=\int_{0}^{a}\frac{f(a,z)-g(a,z)}{(a-z)^{3/2}}dz>0$, but we cannot prove
it [...]. I'm glad if you give some ideas, solutions or examples such that a sign of $I$ is not
determined if exists.

## Formalization notes

* The answer is that the sign is **not** determined. `main` states, for every `a ∈ (0,1)`, that
  there are data satisfying all the hypotheses whose limit is a positive real number, and data
  satisfying all the hypotheses whose limit is a negative real number. This is the natural
  reading of “the sign of `lim I(ε)` is not determined by the hypotheses”: no single sign (and no
  single value `> 0`, `= 0` or `< 0`) holds for all admissible data. It is stronger than the bare
  negation of “the limit is always positive”.
* `a` is fixed in the question (“a given constant”), so the claim is made for every `a ∈ (0,1)`,
  not for one convenient `a`.
* The family `(x_ε, y_ε)` is indexed by a real `ε`, given as functions `x y : ℝ → ℝ`; “as `ε → 0`”
  is read as `ε → 0⁺` (filter `𝓝[>] 0`), since `ε` appears as a positive cut-off
  (`x_ε - ε`). We require `(x_ε, y_ε) ∈ [0,a) × [0,a)` for **every** `ε > 0` and
  `(x_ε, y_ε) → (a, a)`.
* `f, g` are functions `ℝ × ℝ → ℝ` that are continuous on `[0,1] × [0,1]` (`ContinuousOn`); their
  values off the square play no role. Conditions (1) and (2) are stated literally.
* `(x - z)^{3/2}` is `Real.rpow` with exponent `3/2`. The integrals are interval integrals
  `∫ z in 0..x_ε - ε`. For the `ε` that matter (small `ε`, where `x_ε - ε > 0`) the integrand is
  continuous on the closed interval of integration (there `x_ε - z ≥ ε > 0`), so these are
  ordinary Riemann integrals; for large `ε` the value is irrelevant to the limit.
* “the limit” is asserted to exist: `Tendsto (I ...) (𝓝[>] 0) (𝓝 L)` with `L` real.
-/

namespace OMA.S_mo_226362

open Filter Topology Set

/-- The integral `I(ε)` of the question. -/
noncomputable def I (f g : ℝ × ℝ → ℝ) (x y : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..(x ε - ε), f (x ε, z) / (x ε - z) ^ (3 / 2 : ℝ)) -
    ∫ z in (0 : ℝ)..(y ε - ε), g (y ε, z) / (y ε - z) ^ (3 / 2 : ℝ)

/-- The hypotheses of the question, for the constant `a`, the family `(x_ε, y_ε)` and `f, g`. -/
def Hyp (a : ℝ) (x y : ℝ → ℝ) (f g : ℝ × ℝ → ℝ) : Prop :=
  (∀ ε > 0, x ε ∈ Ico 0 a ∧ y ε ∈ Ico 0 a) ∧
  Tendsto (fun ε => (x ε, y ε)) (𝓝[>] 0) (𝓝 (a, a)) ∧
  ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1) ∧ ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) ∧
  (∀ z ∈ Ico 0 a, g (a, z) < f (a, z)) ∧ f (a, a) = g (a, a)

/-- The sign of `lim_{ε → 0} I(ε)` is not determined: for every `a ∈ (0,1)` both a positive and a
negative limit occur. -/
theorem main : ∀ a ∈ Ioo (0 : ℝ) 1,
    (∃ (x y : ℝ → ℝ) (f g : ℝ × ℝ → ℝ) (L : ℝ),
      Hyp a x y f g ∧ Tendsto (I f g x y) (𝓝[>] 0) (𝓝 L) ∧ 0 < L) ∧
    (∃ (x y : ℝ → ℝ) (f g : ℝ × ℝ → ℝ) (L : ℝ),
      Hyp a x y f g ∧ Tendsto (I f g x y) (𝓝[>] 0) (𝓝 L) ∧ L < 0) := by
  sorry

end OMA.S_mo_226362
