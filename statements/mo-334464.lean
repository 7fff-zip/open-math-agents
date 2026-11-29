import Mathlib

/-!
# Logarithmic averages of unimodular completely multiplicative functions

Source: https://mathoverflow.net/questions/334464
Credit: @max-otc

Claim: for every completely multiplicative f : ℕ → ℂ with |f(n)| = 1 for all n ≥ 1,
the limit of (1/log N) * ∑_{n=1}^N f(n)/n as N → ∞ exists (as a complex number).
Conventions: multiplicativity and unit modulus are only required for arguments ≥ 1;
the value f 0 is irrelevant. The question asks 'is it true', so the claim is stated as is.
-/

namespace OMA.S_mo_334464

/-- The logarithmic average of `f` up to `N`: `(1 / log N) * ∑_{n=1}^N f n / n`. -/
noncomputable def logAvg (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  (1 / (Real.log (N : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)

theorem main :
    ∀ f : ℕ → ℂ,
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n) →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) →
      ∃ L : ℂ, Filter.Tendsto (logAvg f) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_334464
