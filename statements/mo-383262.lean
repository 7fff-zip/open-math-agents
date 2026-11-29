import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Is sum_{i,j} |a_i + a_j| p_i p_j >= sum_i p_i |a_i| ?

Source: https://mathoverflow.net/questions/383262
Credit: @xor2k

The question (math110, 6 February 2021) asks:

  conjecture :for any complex numbers $a_{i},i=1,2,\cdots,n$,and $p_{i}\ge 0$ such
  $p_{1}+p_{2}+\cdots+p_{n}=1$,then maybe be have
  $$\sum_{i=1}^{n}\sum_{j=1}^{n}|a_{i}+a_{j}|\cdot p_{i}p_{j}\ge \sum_{i=1}^{n}p_{i}|a_{i}|$$
  How prove this complex inequality?Thanks

Reading choices:
* `n` is any natural number (for `n = 0` the hypothesis `sum p_i = 1` fails, so the
  claim is vacuous there); indices run over `Fin n`.
* `a i` is a complex number, `p i` a real number; `|z|` is the complex modulus `‖z‖`.
* The post's own proof of the real case with equal weights `p_i = 1/n` is a side
  calculation and is not stated separately; it is the special case of the claim.

Numeric check: 200000 random trials (n at most 6, Gaussian complex a_i, random weights)
gave a minimal ratio left side / right side above 1; equality holds for a, -a with
weights 1/2, 1/2.

Disclosure: the page has no answer (0 answers in the cached copy).
-/

namespace OMA.S_mo_383262

open Finset

/-- For complex `a_i` and nonnegative real weights `p_i` summing to `1`,
`sum_{i,j} |a_i + a_j| p_i p_j >= sum_i p_i |a_i|`. -/
theorem main :
    ∀ (n : ℕ) (a : Fin n → ℂ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∑ i, p i * ‖a i‖ ≤ ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j) := by
  sorry

end OMA.S_mo_383262
