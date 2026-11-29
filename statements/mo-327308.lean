import Mathlib

/-!
# Real analytic function of one variable with given set of values

Source: https://mathoverflow.net/questions/327308
Credit: @timlantin

## The problem (as the source states it)

Given two strictly increasing bounded sequences of reals $x_n$ and $y_n$. What is known about
existence of real analytic function $f$ with property $f(x_{n_k})=y_{n_k}$ for some subsequence
$x_{n_k}$ ?

Edit 1: Of course, $y_n$ can't increase too slow or too fast relative to $x_n$ as it was shown in
counterexamples below. So, we can additionally assume the following
($x=\sup x_n,~y=\sup y_n$):

$0<\underline\lim\limits_{n\to\infty}\frac{|x_n-x|}{|y_n-y|},~
\overline\lim\limits_{n\to\infty}\frac{|x_n-x|}{|y_n-y|}<\infty$

or even: $0<\lim\limits_{n\to\infty}\frac{|x_n-x|}{|y_n-y|}<\infty$ if needed.

Edit 2: Clear counterexample is given below. Can one suggest any sufficient conditions on
$x_n, y_n$ for existence of $f$ ?

## Formalization notes

* What is stated is the NEGATIVE answer to the question as amended by Edit 1, in its strongest
  form (the limit of the ratio exists and is a positive real, which implies the liminf/limsup
  form): there are strictly increasing bounded sequences `x`, `y` satisfying the Edit 1 condition
  such that no real analytic `f` satisfies `f (x (φ k)) = y (φ k)` along any subsequence `φ`.
* The answer of Christian Remling (https://mathoverflow.net/a/327332) gives the idea: take
  $x_n \to 0-$ and $y_n = -e^{-1/x_n^2}$; a function analytic at `0` and not identically zero
  near `0` satisfies $|f(x)| \gtrsim |x|^k$ there, so it cannot take such flat values infinitely
  often. Remling's literal pair has $|x_n - x| / |y_n - y| \to \infty$, so by itself it does not
  meet the Edit 1 condition; adding the identity, $y_n = x_n - e^{-1/x_n^2}$, gives a pair whose
  ratio tends to `1` and to which the same flatness argument applies (to `f - id`). So the
  Edit 1 question also has a negative answer, which is what `main` records.
* Real analytic: the source does not say where `f` must be analytic. Analyticity only on an open
  set containing the points `x n` (and not their limit) would make the question trivial, since
  the `x n` are then a discrete closed subset of that set and any values can be interpolated. So
  `f` must be analytic at the limit point `x = sup x_n`, as in Remling's answer (which works on a
  disc around the limit point). `main` only assumes `AnalyticAt ℝ f (⨆ n, x n)`; this is the
  weakest such requirement, so the non-existence stated here covers every reading, in particular
  `f` analytic on all of `ℝ`.
* Bounded is `Bornology.IsBounded (Set.range _)`; `sup x_n` is `⨆ n, x n` (the supremum of a
  bounded real sequence); a subsequence is given by a strictly increasing `φ : ℕ → ℕ`.
* The remaining part of Edit 2 (suggest sufficient conditions on `x_n`, `y_n` for the existence
  of `f`) is an open-ended request with no definite statement, and is not formalized.
-/

namespace OMA.S_mo_327308

open Filter Topology

/-- There are strictly increasing bounded real sequences `x`, `y` with
`|x n - sup x| / |y n - sup y|` converging to a positive real, such that no function analytic at
`sup x` takes the value `y n` at `x n` along a subsequence. -/
theorem main : ∃ x y : ℕ → ℝ,
    StrictMono x ∧ StrictMono y ∧
    Bornology.IsBounded (Set.range x) ∧ Bornology.IsBounded (Set.range y) ∧
    (∃ L : ℝ, 0 < L ∧
      Tendsto (fun n => |x n - ⨆ k, x k| / |y n - ⨆ k, y k|) atTop (𝓝 L)) ∧
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (⨆ k, x k) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (x (φ k)) = y (φ k) := by
  sorry

end OMA.S_mo_327308
