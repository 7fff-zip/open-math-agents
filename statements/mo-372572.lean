import Mathlib

/-!
# Bias of consecutive primes towards being incongruent mod 3

Source: https://mathoverflow.net/questions/372572
Credit: @jarrettbranch

Let `f_1(n)` (resp. `f_2(n)`) be the number of pairs of consecutive primes `≤ n` which are
incongruent (resp. congruent) modulo 3. The Lemke Oliver–Soundararajan conjecture implies
*lim_{n→∞} log(f_1(n) - f_2(n)) / log n = 1*, and the question asks in particular: *can it at least
be shown that there is no n such that f_2(n) > f_1(n)?*

Conventions:
* Consecutive pairs are `(p_i, p_{i+1})` with `p_{i+1} ≤ n`, `p_i = Nat.nth Nat.Prime i`.
* `main` states both: `f_2(n) ≤ f_1(n)` for all `n`, and the limit (with the difference in `ℝ`).
-/

namespace OMA.S_mo_372572

open Filter Topology

/-- `p_i`. -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- `f_1(n)`. -/
noncomputable def f1 (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ p i % 3 ≠ p (i + 1) % 3).card

/-- `f_2(n)`. -/
noncomputable def f2 (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ p i % 3 = p (i + 1) % 3).card

/-- The two statements of mo-372572. -/
theorem main : (∀ n, f2 n ≤ f1 n) ∧
    Tendsto (fun n : ℕ => Real.log ((f1 n : ℝ) - f2 n) / Real.log n) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_372572
