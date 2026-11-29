import Mathlib

/-!
# The total Wronskian

Source: https://mathoverflow.net/questions/342982
Credit: @xor2k

The question (W. mu, MathOverflow 342982, 2 October 2019) reads:
  Given a sequence of function, F = {f_1(x,t), f_2(x,t), ..., f_m(x,t)}, we define the total
  Wronski determinant of this set of functions as W(F) = det (F; D_x F; D_t F; ...; D_J F),
  where the order of the determinant is m, which equals the number of all possible derivatives
  with ord <= n. That is to say, m is cann't take all the number in N.
  For example, when n=2, m=1+2+3=6. We can take F={f_1,f_2,...,f_6} and
  W(F) = det (F; D_x F; D_t F; D_xx F; D_tt F; D_xt F).
  My question is: Suppose that f(x,t) is an analytic function, and f_x f_t != 0, then whether
  the determinant W({f,f^2,...,f^m}) is not identically zero?

What is stated: the positive claim as asked, namely that for every analytic f with
f_x f_t != 0 and every admissible order m, the total Wronskian W({f, f^2, ..., f^m}) is not
identically zero.

Reading choices:
* f is a real analytic function on all of R^2 (`AnalyticOnNhd ℝ f Set.univ`), with
  coordinates p = (x, t).
* f_x f_t != 0 is read in its strongest form: f_x(p) f_t(p) != 0 at every point p. This makes
  the stated claim as weak as possible.
* Not identically zero means: there is a point p with W(p) != 0 (weakest form of the conclusion).
* D_x and D_t are the ordinary partial derivatives (`deriv` along one coordinate), and for a
  multi-index (i, j) the row D^(i,j) F applies D_t j times and then D_x i times. For analytic
  functions the order of mixed partials is irrelevant.
* The admissible orders are m = (n+1)(n+2)/2 for n = 0, 1, 2, ... (the number of multi-indices
  (i, j) with i + j <= n; the row F itself is the multi-index (0, 0)), as in the example n = 2,
  m = 6. Column k (k = 1, ..., m) is the function f^k.
* The post orders the rows by total order; the order of rows only changes the sign of the
  determinant, so the claim is stated for every enumeration e of the multi-indices (all these
  forms are equivalent).

Disclosure: the source page has no answers.
-/

namespace OMA.S_mo_342982

/-- Multi-indices (i, j) of total order at most n. -/
def MI (n : ℕ) : Type := {α : ℕ × ℕ // α.1 + α.2 ≤ n}

/-- The number of multi-indices of order at most n, the admissible order of the determinant. -/
def dim (n : ℕ) : ℕ := (n + 1) * (n + 2) / 2

/-- Partial derivative in the first variable x. -/
noncomputable def px (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => deriv (fun s => g (s, p.2)) p.1

/-- Partial derivative in the second variable t. -/
noncomputable def pt (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => deriv (fun s => g (p.1, s)) p.2

/-- The partial derivative D^(i,j): j times in t, then i times in x. -/
noncomputable def D (α : ℕ × ℕ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := px^[α.1] (pt^[α.2] g)

/-- The total Wronskian of {f, f^2, ..., f^m}, m = dim n, at the point p; row r is the
derivative D^(e r) and column c is the function f^(c+1). -/
noncomputable def W (f : ℝ × ℝ → ℝ) (n : ℕ) (e : Fin (dim n) ≃ MI n) (p : ℝ × ℝ) : ℝ :=
  (Matrix.of fun r c : Fin (dim n) => D (e r).1 (f ^ (c.val + 1)) p).det

/-- For analytic f with f_x f_t != 0, the total Wronskian of {f, ..., f^m} is not identically
zero, for every admissible m. -/
theorem main : ∀ f : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ → (∀ p, px f p * pt f p ≠ 0) →
    ∀ (n : ℕ) (e : Fin (dim n) ≃ MI n), ∃ p, W f n e p ≠ 0 := by
  sorry

end OMA.S_mo_342982
