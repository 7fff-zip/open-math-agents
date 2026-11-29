import Mathlib

/-!
# Closed-form expression for a binomial minimum recurrence

Source: https://mathoverflow.net/questions/350824

Question (MathOverflow 350824, 2020). For all `n ∈ ℕ`, let
`𝒜_n := {⌈n / 2⌉, ⌈n / 2⌉ + 1, ..., n - 1}` and define
`f(n) := min_{a ∈ 𝒜_n} (1 / 4) * binom(n, a) * f(a)` for `n ≥ 4`, and `f(n) := 1` for `n ≤ 3`.
Find a closed-form expression for `f(n)`.

For `n ≥ 3`, the minimum is attained at `a = n - 1` for `4 ≤ n ≤ 13` and at `a = ⌈n / 2⌉` for all
`n ≥ 14`, yielding the closed form
`f(n) = n! / (6 * 4^(⌈n / 2^ℓ⌉ + ℓ - 3) * ∏_{k=0}^{ℓ-1} ⌊(n + 2^k - 1) / 2^(k+1)⌋!)`,
where `ℓ` is the smallest natural number such that `n ≤ 13 * 2^ℓ` (equivalently
`ℓ = max(0, ⌈log₂(n / 13)⌉)`, and `⌊(n + 2^k - 1) / 2^(k+1)⌋ = rni(n / 2^(k+1))` with half-integers
rounded down).

Conventions:
* `⌈n / 2⌉` on `ℕ` is `(n + 1) / 2`, so `𝒜_n` is `Finset.Ico ((n + 1) / 2) n`.
* `f` is valued in `ℚ` (all values are exact positive rationals).
* `steps n` is the halving depth `ℓ = min {k : ℕ | n ≤ 13 * 2^k}`.
-/

namespace OMA.S_mo_350824

/-- The recurrence `f(n) = min_{⌈n/2⌉ ≤ a < n} (1/4) * binom(n, a) * f(a)` for `n ≥ 4`,
and `f(n) = 1` for `n < 4`. -/
def f : ℕ → ℚ
  | n =>
    if h : 4 ≤ n then
      (Finset.Ico ((n + 1) / 2) n).attach.inf'
        (Finset.Nonempty.attach (Finset.nonempty_Ico.mpr (by omega)))
        (fun a => (1 / 4 : ℚ) * (n.choose a.1 : ℚ) * f a.1)
    else 1
termination_by n => n
decreasing_by
  have := (Finset.mem_Ico.mp a.2).2
  omega

/-- Number of ceiling-halvings `n ↦ ⌈n / 2⌉` needed to reach `≤ 13`, equal to
`min {k : ℕ | n ≤ 13 * 2^k}`. -/
def steps : ℕ → ℕ
  | n => if h : n ≤ 13 then 0 else 1 + steps ((n + 1) / 2)
termination_by n => n
decreasing_by omega

/-- The explicit closed form for `f(n)` (`n ≥ 3`). -/
def closedForm (n : ℕ) : ℚ :=
  let ℓ := steps n
  let m := (n + 2 ^ ℓ - 1) / 2 ^ ℓ
  (n.factorial : ℚ) /
    (6 * (4 : ℚ) ^ (m + ℓ - 3) *
      ∏ k ∈ Finset.range ℓ, (((n + 2 ^ k - 1) / 2 ^ (k + 1)).factorial : ℚ))

/-- Closed-form expression for `f(n)` for all `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → f n = closedForm n := by
  sorry

end OMA.S_mo_350824
