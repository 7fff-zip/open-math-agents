import Mathlib

/-!
# Truncated ℓ¹-norm of the coefficients versus the supremum norm on the unit disc

Source: https://mathoverflow.net/questions/426978
Credit: @ivillar

Status: open question (MathOverflow, Calculix, 2022-07-20).

Let $p=a_{0}+a_{1}z+\ldots+a_{n}z^{n}$ be a polynomial and
$\|p\|_{\ell^{1},\text{trun.}}:=\sum_{k=1}^{n}|a_{k}|$. Does there exist $C>0$ (independent of
$n=\deg(p)$) such that
$$\|p\|_{\ell^{1},\text{trun.}}\leq C\|p\|_{\infty},\qquad \|p\|_{\infty}:=\sup_{|z|\leq1}|p(z)|?$$

`main` states that the answer is yes. A disproof shows that no such constant exists.

Formalization notes:
* A complex polynomial of degree at most `n` is given by its coefficients `a 0, …, a n`;
  allowing `a n = 0` changes nothing, since zero coefficients do not contribute to either side.
* `‖p‖_∞ ≤ M` is stated as `‖p z‖ ≤ M` for every `z` with `‖z‖ ≤ 1`; so `main` says that
  the truncated sum is at most `C * M` for every such bound `M` (equivalently, for the supremum,
  which is attained).
-/

namespace OMA.S_mo_426978

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℕ → ℂ) (M : ℝ),
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range (n + 1), a k * z ^ k‖ ≤ M) →
    ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ C * M := by
  sorry

end OMA.S_mo_426978
