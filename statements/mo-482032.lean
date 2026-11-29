import Mathlib

/-!
# Square Roots of Non-Negative Even Functions

Source: https://mathoverflow.net/questions/482032
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the cached full text was not
available); the posing sentences below are fully visible there.

The question (Ethan Ross, MathOverflow 482032, 8 November 2024) reads:
  Suppose you have a smooth function f : R -> R with the following properties.
  * f(0) = 0 and f(x) > 0 for all x /= 0
  * f(x) is even (i.e. f(-x) = f(x) for all x in R)
  Question: Does f(x) admit a smooth square root?

What is stated: the positive claim as asked, for every such f: if f : R -> R is smooth, f(0) = 0,
f(x) > 0 for all x /= 0 and f is even, then there is a smooth h : R -> R with h(x)^2 = f(x) for
all x.

Reading choices:
* Smooth means C^infinity, `ContDiff ℝ (⊤ : ℕ∞)` (not analytic), for f and for the square root.
* A square root of f is a real function h with h(x)^2 = f(x) for every real x.
* The question is about an arbitrary f with the listed properties, so the claim quantifies over
  all of them (the post itself notes the case of a nonzero Taylor coefficient is easy and asks
  about the flat case; the claim as stated covers both).

Disclosure: the answers on the page were not available offline (catalogue copy only), so it is
not known here whether an answer already settles it.
-/

namespace OMA.S_mo_482032

/-- The claim asked: every smooth even f with f(0) = 0 and f > 0 off 0 has a smooth
square root. -/
theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → f 0 = 0 → (∀ x, x ≠ 0 → 0 < f x) →
    (∀ x, f (-x) = f x) → ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x, h x ^ 2 = f x := by
  sorry

end OMA.S_mo_482032
