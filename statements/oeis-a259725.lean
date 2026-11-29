import Mathlib

/-!
# OEIS A259725: conjecture on limits of G(n)/n, E(n)/n, L(n)/n

Source: https://oeis.org/A259725
Credit: @max-otc

Let r = sqrt 2, s = sqrt 3 and f(k) = floor(s*floor(r*k)) - floor(r*floor(s*k)). G, E, L enumerate (increasingly, from index 1) the positive k with f(k) > 0, f(k) = 0, f(k) < 0 respectively (E is A259725).
The claim: the limits g = lim G(n)/n, e = lim E(n)/n, el = lim L(n)/n exist and 1/g + 1/e + 1/el = 1.
Convention: G(n) = Nat.nth P (n-1) for n ≥ 1.
Not stated here: the general conjecture for arbitrary distinct reals r, s (only r = sqrt 2, s = sqrt 3 is stated).
-/

namespace OMA.S_oeis_a259725

/-- f(k) = floor(sqrt 3 * floor(sqrt 2 * k)) - floor(sqrt 2 * floor(sqrt 3 * k)). -/
noncomputable def f (k : ℕ) : ℤ :=
  ⌊Real.sqrt 3 * (⌊Real.sqrt 2 * k⌋ : ℝ)⌋ - ⌊Real.sqrt 2 * (⌊Real.sqrt 3 * k⌋ : ℝ)⌋

/-- G n: the n-th (n ≥ 1) positive k with f k > 0. -/
noncomputable def G (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ 0 < f k) (n - 1)

/-- E n: the n-th (n ≥ 1) positive k with f k = 0. -/
noncomputable def E (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ f k = 0) (n - 1)

/-- L n: the n-th (n ≥ 1) positive k with f k < 0. -/
noncomputable def L (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ f k < 0) (n - 1)

theorem main : ∃ g e el : ℝ,
    Filter.Tendsto (fun n : ℕ => (G n : ℝ) / n) Filter.atTop (nhds g) ∧
    Filter.Tendsto (fun n : ℕ => (E n : ℝ) / n) Filter.atTop (nhds e) ∧
    Filter.Tendsto (fun n : ℕ => (L n : ℝ) / n) Filter.atTop (nhds el) ∧
    1 / g + 1 / e + 1 / el = 1 := by
  sorry

end OMA.S_oeis_a259725
