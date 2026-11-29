import Mathlib

/-!
# A non-increasing `ℓ²` sequence is determined by its `ℓᵖ` norms

Source: https://mathoverflow.net/questions/17632

Question (MathOverflow 17632). Can we recover (the first `M` terms of) a non-increasing `ℓ²`
sequence `(c_n)` if we know `‖c‖ₚᵖ = ∑ c_nᵖ` for `p = 2, 3, 4, …`? The (accepted) answer: with
exact values this is possible, since `c₁ = ‖c‖_∞ = lim ‖c‖ₚ`; subtracting `c₁ᵖ` from every power sum
and repeating recovers `c₂`, and so on (numerically this is ill-conditioned).

`main` states the mathematical content of that answer: a non-increasing, non-negative,
square-summable real sequence is uniquely determined by its power sums `∑ c_nᵖ`, `p ≥ 2`.

Translation choices:
* Sequences are indexed by `ℕ` and take non-negative real values (the question's `c_n^p` for all
  integers `p ≥ 2`, and its recovery procedure, concern non-negative terms).
* "Non-increasing" is `Antitone`; "`ℓ²`" is summability of `c_n²` (which makes every power sum
  with `p ≥ 2` converge).
-/

namespace OMA.S_mo_17632

/-- Non-increasing non-negative `ℓ²` sequences with the same power sums `∑ c_nᵖ` (`p ≥ 2`) are
equal. -/
theorem main : ∀ c d : ℕ → ℝ, (∀ n, 0 ≤ c n) → (∀ n, 0 ≤ d n) → Antitone c → Antitone d →
    Summable (fun n => c n ^ 2) → Summable (fun n => d n ^ 2) →
    (∀ p : ℕ, 2 ≤ p → ∑' n, c n ^ p = ∑' n, d n ^ p) → c = d := by
  sorry

end OMA.S_mo_17632
