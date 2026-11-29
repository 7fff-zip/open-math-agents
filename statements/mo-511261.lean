import Mathlib

/-!
# Lower bound for expression with biggest gaps in sumsets

Source: https://mathoverflow.net/questions/511261/lower-bound-for-expression-with-biggest-gaps-in-sumsets
Credit: @xor2k

The question (MathOverflow 511261) reads:
  Let $A =\{a_1<a_2<\dots <a_h\}$, $h\geq 2$ be a set of real numbers. Define
  $$ g(A):= \max_{1\leq i\leq h-1} (a_{i+1}-a_i) $$
  the biggest gap between consecutive members of $A$ and define $d(A) = a_h-a_1$. Let $nA$
  denote the set $A+A+\cdots+A$ ($n$ times).
  In a comment to one of the answers to the above question an example for $A$ such that
  $g(A)+g(3A)-2g(2A) = -1 < 0$ has been given by another person. It is
  $A = \{0,1,2,6,10,11,14,15\}$ [...]
  Can we find a lower bound for:
  $$\frac{g(A)+g(3A)-2g(2A)}{d(A)}?$$
  Is the lower bound $< -1/15$?

What is stated: the yes-or-no question 'Is the lower bound < -1/15?'. The lower bound is read
as the greatest lower bound (infimum) of the ratio over all finite sets A of real numbers with
at least two elements (the example of the question has ratio -1/15). The infimum is below
-1/15 exactly when some admissible A has ratio below -1/15, so `main` asserts the existence
of such an A. The open-ended first question (find a lower bound) is not stated.

Conventions:
* A is a `Finset ℝ` with `2 ≤ A.card` (the condition h >= 2).
* `g A` is the largest difference b - a over pairs a < b of members of A with no member of A
  strictly between them (consecutive members); for h >= 2 this is the max of the question.
* `d A` is the largest member minus the smallest member, written with `sSup` and `sInf` of
  the finite set.
* 2A = A + A and 3A = A + A + A are pointwise sumsets of finite sets (`open Pointwise`).
-/

namespace OMA.S_mo_511261

open Pointwise

/-- The biggest gap `g(A)` between consecutive members of a finite set `A` of reals. -/
noncomputable def g (A : Finset ℝ) : ℝ :=
  sSup {x : ℝ | ∃ a ∈ A, ∃ b ∈ A, a < b ∧ (∀ c ∈ A, ¬ (a < c ∧ c < b)) ∧ x = b - a}

/-- The diameter `d(A) = a_h - a_1` of a finite set `A` of reals. -/
noncomputable def d (A : Finset ℝ) : ℝ :=
  sSup (A : Set ℝ) - sInf (A : Set ℝ)

/-- The lower bound (infimum) of `(g(A) + g(3A) - 2 g(2A)) / d(A)` over finite sets of at
least two reals is smaller than `-1/15`: some such `A` has ratio below `-1/15`. -/
theorem main :
    ∃ A : Finset ℝ, 2 ≤ A.card ∧
      (g A + g (A + A + A) - 2 * g (A + A)) / d A < -1 / 15 := by
  sorry

end OMA.S_mo_511261
