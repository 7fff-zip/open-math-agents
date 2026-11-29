import Mathlib

/-!
# Weak piecewise syndetic property for sets of positive upper density

Source: https://mathoverflow.net/questions/348196
Credit: @max-otc

The asker wonders whether every increasing sequence `a` of naturals with positive upper density
satisfies: for every `ε > 0` there is `L > 0` such that there are arbitrarily large intervals
`[a_p, a_q]` in which the total length of the gaps `[a_k, a_{k+1}]` with `a_{k+1} - a_k > L`
is less than `ε` times the length `a_q - a_p`. The asker believes this is false, so the
statement is the negation of 'all such sequences have the property'.
Conventions: `a : ℕ → ℕ` strictly increasing, indices from 0. Positive upper density is
encoded as: exists `c > 0` with `c * n ≤ #{k ≤ n | a k ≤ n}` for infinitely many `n`.
'Arbitrarily large' means `a p ≥ N` for every `N`, with `p < q`.
Not stated here: the asker's remark about the example of a non piecewise syndetic set.
-/

namespace OMA.S_mo_348196

/-- Positive upper density of the range of `a`. -/
def PosUpperDensity (a : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop,
    c * (n : ℝ) ≤ (((Finset.range (n + 1)).filter (fun k => a k ≤ n)).card : ℝ)

/-- The weak piecewise syndetic property from the question. -/
def WeakProperty (a : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ p q : ℕ, p < q ∧ N ≤ a p ∧
    ((Finset.Ico p q).filter (fun k => L < a (k + 1) - a k)).sum
      (fun k => ((a (k + 1) : ℝ) - (a k : ℝ)))
      < ε * ((a q : ℝ) - (a p : ℝ))

theorem main : ¬ (∀ a : ℕ → ℕ, StrictMono a → PosUpperDensity a → WeakProperty a) := by
  sorry

end OMA.S_mo_348196
