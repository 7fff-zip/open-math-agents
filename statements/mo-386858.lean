import Mathlib

/-!
# Do Pareto critical points form an attractor of a descent algorithm?

Source: https://mathoverflow.net/questions/386858
Credit: @koolkao

## The problem (as the source states it)

Let $d\in\mathbb N$, $k\in\mathbb N$ and $f:\mathbb R^d\to\mathbb R^k$ be differentiable. Say that
$v\in\mathbb R^d$ is a descent direction at $x\in\mathbb R^d$ if ${\rm D}f(x)v<0$ (component-wise)
and that $x$ is locally Pareto critical if there is no descent direction at $x$.
A typical descent algorithm is of the form of a discrete dynamical system
$$x_{n+1}=g(x_n):=x_n+t(x_n)v(x_n)\tag1,$$ where $t:\mathbb R^d\to(0,\infty)$ is a step size
function and $v:\mathbb R^d\to\mathbb R^d$ is such that either $v(x)=0$ or $v(x)$ is a descent
direction. Note that a point is a fixed point of $g$ if and only if it is Pareto critical.
I've read that the set of locally Pareto critical points is an attractor of the dynamical system
$(1)$. How can we show this?

## Formalization notes

* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`, `ℝ^k` is `Fin k → ℝ`, `Df(x)` is `fderiv ℝ f x`, and
  differentiable is `Differentiable ℝ f`. The step size is `t : ℝ^d → ℝ` with `0 < t x` for all
  `x`; `v` is an arbitrary map with `v x = 0` or `v x` a descent direction at `x`.
* `v` is a descent direction at `x` if `fderiv ℝ f x v j < 0` for every component `j`;
  `ParetoCritical f` is the set `C` of points with no descent direction.
* The source does not define attractor. We use the weakest property shared by the usual notions
  (Milnor attractor, Conley attractor, asymptotically stable set): there is an open set `U ⊇ C`
  such that every orbit of `g` starting in `U` approaches `C`, i.e.
  `Metric.infDist (g^[n] x₀) C → 0`. Each usual definition implies this property, so its
  failure answers the question negatively for all of them.
* The claim is false (answer by gmvh: `d = k = 1`, `f(x) = x²`, `t ≡ 1`, `v(x) = −sign x`;
  orbits fall into 2-cycles on both sides of `0`), so `main` states its negation.
* `k = 0` is allowed, as in the source: then `C` is empty and the property holds trivially, so
  this case does not make the negated statement easier.
-/

namespace OMA.S_mo_386858

open Filter Topology

/-- `w` is a descent direction of `f` at `x`: `Df(x) w < 0` componentwise. -/
def IsDescentDir {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → (Fin k → ℝ))
    (x w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j, fderiv ℝ f x w j < 0

/-- The set of locally Pareto critical points: no descent direction exists. -/
def ParetoCritical {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → (Fin k → ℝ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ¬ ∃ w, IsDescentDir f x w}

/-- The set of locally Pareto critical points need not attract the orbits of a descent
algorithm, even in the weakest sense. -/
theorem main : ¬ (∀ (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → (Fin k → ℝ))
    (t : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    Differentiable ℝ f → (∀ x, 0 < t x) → (∀ x, v x = 0 ∨ IsDescentDir f x (v x)) →
    ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ ParetoCritical f ⊆ U ∧
      ∀ x₀ ∈ U, Tendsto (fun n => Metric.infDist ((fun x => x + t x • v x)^[n] x₀)
        (ParetoCritical f)) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_386858
