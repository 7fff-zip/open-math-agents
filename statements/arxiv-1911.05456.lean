import Mathlib

/-!
# A conjectural series for 1/π with generalized central trinomial coefficients

Source: https://arxiv.org/abs/1911.05456 (Zhi-Wei Sun, "New series for powers of π and
related congruences"). From the abstract: "we conjecture that
`∑_{k=0}^∞ (39480k+7321)/(-29700)^k · T_k(14,1) · T_k(11,-11)² = 6795√5/π`", where "the
generalized central trinomial coefficient `T_k(b,c)` denotes the coefficient of `x^k` in the
expansion of `(x² + bx + c)^k`".

The series converges absolutely: `T_k(14,1)` grows like `16^k` and `|T_k(11,-11)|` like
`(√165)^k`, while `16 · 165 < 29700`. The identity is stated with `HasSum`.

The integrality part of the companion OEIS entry A328786 is stated separately in
`statements/oeis-a328786.lean`; this file states the series identity itself.

Credit: @Evyrrun
-/

namespace OMA.S_arxiv_1911_05456

open Polynomial

/-- The generalized central trinomial coefficient `T_k(b,c)`: the coefficient of `x^k` in
`(x² + bx + c)^k`. -/
noncomputable def T (b c : ℤ) (k : ℕ) : ℤ := ((X ^ 2 + C b * X + C c) ^ k).coeff k

theorem main :
    HasSum (fun k : ℕ => (39480 * (k : ℝ) + 7321) / (-29700 : ℝ) ^ k *
        (T 14 1 k : ℝ) * (T 11 (-11) k : ℝ) ^ 2)
      (6795 * Real.sqrt 5 / Real.pi) := by
  sorry

end OMA.S_arxiv_1911_05456
