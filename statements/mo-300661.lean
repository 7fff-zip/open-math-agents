import Mathlib

/-!
# Is each Swiatkowski function with closed graph continuous?

Source: https://mathoverflow.net/questions/300661/is-each-swiatkowski-function-with-closed-graph-continuous
Credit: @xor2k

The question (MathOverflow 300661) reads:
  A function f : R -> R is called Swiatkowski if for any connected subset C of R and points
  a, b in C with f(a) < f(b) there exists a continuity point x in C minus {a, b} of the function
  f such that f(a) < f(x) < f(b).
  Problem. Is each Swiatkowski function f : R -> R with closed graph continuous?

What is stated: the answer YES, for every function `f : ℝ → ℝ`.

Conventions:
* A connected subset of `ℝ` is a set `C` with `IsConnected C` (nonempty and preconnected; the
  sets in the definition contain `a` and `b`, so they are nonempty anyway).
* A continuity point of `f` is a point `x` with `ContinuousAt f x`.
* The graph of `f` is the set `{p : ℝ × ℝ | p.2 = f p.1}`, closed in the product topology of
  `ℝ × ℝ`.
-/

namespace OMA.S_mo_300661

/-- `f` is a Swiatkowski function: for every connected `C ⊆ ℝ` and `a, b ∈ C` with
`f a < f b` there is a continuity point `x ∈ C \ {a, b}` of `f` with `f a < f x < f b`. -/
def IsSwiatkowski (f : ℝ → ℝ) : Prop :=
  ∀ C : Set ℝ, IsConnected C → ∀ a ∈ C, ∀ b ∈ C, f a < f b →
    ∃ x ∈ C \ {a, b}, ContinuousAt f x ∧ f a < f x ∧ f x < f b

/-- Every Swiatkowski function `ℝ → ℝ` with closed graph is continuous. -/
theorem main :
    ∀ f : ℝ → ℝ, IsSwiatkowski f → IsClosed {p : ℝ × ℝ | p.2 = f p.1} → Continuous f := by
  sorry

end OMA.S_mo_300661
