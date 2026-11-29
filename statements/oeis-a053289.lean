import Mathlib

/-!
# A053289: first differences of consecutive perfect powers

Source: https://oeis.org/A053289
Credit: @gaudinfrederic

Conjecture (verbatim in the entry, quoting Michel Waldschmidt):
"Conjecture 1.3 (Pillai). Let k be a positive integer. The equation
x^p - y^q = k where the unknowns x, y, p and q take integer values, all
>= 2, has only finitely many solutions (x,y,p,q). This means that in the
increasing sequence of perfect powers [A001597] the difference between
two consecutive terms [the present sequence] tends to infinity."

`main` states Pillai's conjecture; the equivalent reformulation as the
divergence of the present sequence is not formalized separately.

## Encoding

* `sol k` is the set of quadruples `(x, y, p, q)` with all components
  `≥ 2` and `x^p - y^q = k`. `ℕ` subtraction is exact here: `k ≥ 1`
  already forces `x^p > y^q`.
-/

namespace OMA.S_oeis_a053289

/-- Solutions `(x, y, p, q)`, all `≥ 2`, of Pillai's equation
`x^p - y^q = k`. -/
def sol (k : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {v | 2 ≤ v.1 ∧ 2 ≤ v.2.1 ∧ 2 ≤ v.2.2.1 ∧ 2 ≤ v.2.2.2 ∧
    v.1 ^ v.2.2.1 - v.2.1 ^ v.2.2.2 = k}

/-- Pillai's conjecture: for each `k ≥ 1` the equation `x^p - y^q = k`
has only finitely many solutions with `x, y, p, q ≥ 2`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → (sol k).Finite := by
  sorry

end OMA.S_oeis_a053289
