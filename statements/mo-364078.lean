import Mathlib

/-!
# A density conjecture related to the 3x+1 problem

Source: https://mathoverflow.net/questions/364078
Credit: @jarrettbranch

With `T(n) = 3n + 1` for odd `n` and `n/2` for even `n`, let
`π_a(x) = #{n ≤ x : T^j(n) = a for some j}`. The question discusses (and asks for heuristics for)
*Conjecture A: For each a ≢ 0 (mod 3), there is a positive constant c_a such that π_a(x) ≥ c_a x,
∀ x ≥ a.*

Conventions:
* `a ≥ 1` and `n` ranges over positive integers `n ≤ x`; `x` ranges over natural numbers `≥ a`.
* `main` states Conjecture A.
-/

namespace OMA.S_mo_364078

/-- The Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `π_a(x)`: the number of `n ≤ x` whose trajectory reaches `a`. -/
noncomputable def piA (a x : ℕ) : ℕ := Nat.card {n : ℕ // 0 < n ∧ n ≤ x ∧ ∃ j, T^[j] n = a}

/-- Conjecture A. -/
theorem main : ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, a ≤ x →
    c * x ≤ piA a x := by
  sorry

end OMA.S_mo_364078
