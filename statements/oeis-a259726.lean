import Mathlib

/-!
# OEIS A259726 companion conjecture: densities of G, E, L for r = sqrt 2, s = sqrt 3

Source: https://oeis.org/A259726
Credit: @max-otc

Let f(k) = floor(s * floor(r*k)) - floor(r * floor(s*k)) with r = sqrt 2, s = sqrt 3.
G, E, L are the increasing enumerations (indices n ≥ 1) of the k ≥ 1 with f k > 0, f k = 0, f k < 0.
Claim: the limits g = lim G(n)/n, e = lim E(n)/n, el = lim L(n)/n all exist, and 1/g + 1/e + 1/el = 1.
Conventions: G(n) is Nat.nth of the predicate at index n - 1. Real division is used.
-/

namespace OMA.S_oeis_a259726

/-- f(k) = floor(sqrt 3 * floor(sqrt 2 * k)) - floor(sqrt 2 * floor(sqrt 3 * k)). -/
noncomputable def f (k : ℕ) : ℤ :=
  ⌊Real.sqrt 3 * (⌊Real.sqrt 2 * k⌋ : ℝ)⌋ - ⌊Real.sqrt 2 * (⌊Real.sqrt 3 * k⌋ : ℝ)⌋

/-- The n-th (n ≥ 1) positive integer k satisfying the predicate p. -/
noncomputable def enum (p : ℤ → Prop) (n : ℕ) : ℕ :=
  Nat.nth (fun k => 0 < k ∧ p (f k)) (n - 1)

theorem main :
    ∃ g e el : ℝ,
      Filter.Tendsto (fun n : ℕ => (enum (fun z => 0 < z) n : ℝ) / n) Filter.atTop (nhds g) ∧
      Filter.Tendsto (fun n : ℕ => (enum (fun z => z = 0) n : ℝ) / n) Filter.atTop (nhds e) ∧
      Filter.Tendsto (fun n : ℕ => (enum (fun z => z < 0) n : ℝ) / n) Filter.atTop (nhds el) ∧
      1 / g + 1 / e + 1 / el = 1 := by
  sorry

end OMA.S_oeis_a259726
