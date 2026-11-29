import Mathlib

/-!
# A functional inequality

Source: https://mathoverflow.net/questions/168372/a-functional-inequality
Credit: @xor2k

The question (MathOverflow 168372) reads:
  $g:[0,1]\to[0,1]$ continuously differentiable and increasing such that for all integers $t>0$
  and for all $r\in(0,1)$, $g(r^{t+1})>g(r)\cdot g(r^t)$. Does this imply that for all
  $r\in(0,1)$, and $m,n \in N$, $g(r^{m+n})>g(r^m)\cdot g(r^n)$? If not, what can be a counter
  example?
  [...]
  Edit: I missed this out, when I posted initially: $g(0)=0$ and $g(1)=1$

What is stated: the implication that the question asks about, for every such `g`, with all the
hypotheses of the post including the two boundary values of the edit. (The implication is
false; the proof file is a disproof with an explicit `g`.)

Reading choices:
* `g` is a function on the reals; only its values on `[0,1]` are constrained. `g : [0,1] → [0,1]`
  is the hypothesis that `g x` lies in `[0,1]` for every `x` in `[0,1]`.
* continuously differentiable: `ContDiffOn ℝ 1 g (Set.Icc 0 1)`, the usual meaning of C^1 on a
  closed interval (one-sided at the two end points).
* increasing: strictly increasing on `[0,1]` (`StrictMonoOn`). This is the stronger of the two
  usual readings, so the implication stated here is the weaker one; its failure also refutes
  the implication for the reading nondecreasing.
* integers `t > 0`: `t : ℕ` with `0 < t`.
* `m, n ∈ N`: positive integers, `0 < m` and `0 < n`. With `m = 0` the conclusion would read
  `g (r^n) > g 1 * g (r^n) = g (r^n)`, which is false for every `g`, so zero cannot be meant.
* `r ∈ (0,1)`: `r ∈ Set.Ioo 0 1`; powers are natural number powers of reals.
-/

namespace OMA.S_mo_168372

/-- Does `g (r^(t+1)) > g r * g (r^t)` for all integers `t > 0` and all `r` in `(0,1)` imply
`g (r^(m+n)) > g (r^m) * g (r^n)` for all positive integers `m, n` and all `r` in `(0,1)`, when
`g : [0,1] → [0,1]` is continuously differentiable and increasing with `g 0 = 0` and `g 1 = 1`? -/
theorem main :
    ∀ g : ℝ → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (0 : ℝ) 1) →
      ContDiffOn ℝ 1 g (Set.Icc (0 : ℝ) 1) →
      StrictMonoOn g (Set.Icc (0 : ℝ) 1) →
      g 0 = 0 →
      g 1 = 1 →
      (∀ t : ℕ, 0 < t → ∀ r ∈ Set.Ioo (0 : ℝ) 1, g (r ^ (t + 1)) > g r * g (r ^ t)) →
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ m n : ℕ, 0 < m → 0 < n →
        g (r ^ (m + n)) > g (r ^ m) * g (r ^ n) := by
  sorry

end OMA.S_mo_168372
