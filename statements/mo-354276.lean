import Mathlib

namespace OMA.S_mo_354276

/-- A rational sequence `a : ℕ → ℚ` is holonomic if it satisfies a linear recurrence
`a (n + k) = ∑ i < k, p_i(n) a(n + i)` for all `n ≥ 1` with rational function coefficients
`p_i(x) ∈ ℚ(x)` having no poles at positive integers. -/
def IsHolonomic (a : ℕ → ℚ) : Prop :=
  ∃ (k : ℕ) (p q : Fin k → Polynomial ℚ),
    0 < k ∧
    (∀ (i : Fin k) (n : ℕ), 1 ≤ n → (q i).eval (n : ℚ) ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      a (n + k) = ∑ i : Fin k, ((p i).eval (n : ℚ) / (q i).eval (n : ℚ)) * a (n + i.1))

/-- The least common denominator `D_n` of `a(1), a(2), …, a(n)`, i.e., the least positive
integer `D` such that `a(i) ∈ (1 / D) ℤ` for all `1 ≤ i ≤ n`. -/
def leastCommonDenom (a : ℕ → ℚ) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun i => (a i).den)

/-- Does the least common denominator `D_n` of a holonomic rational sequence always grow
at least exponentially whenever it is unbounded?
No: there exists a holonomic sequence `a : ℕ → ℚ` whose least common denominators `D_n`
are unbounded yet grow strictly slower than `c^n` for every `c > 1`. -/
theorem main :
    ∃ a : ℕ → ℚ,
      IsHolonomic a ∧
      (∀ M : ℕ, ∃ n : ℕ, M < leastCommonDenom a n) ∧
      (∀ c : ℝ, 1 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (leastCommonDenom a n : ℝ) < c ^ n) := by
  sorry

end OMA.S_mo_354276
