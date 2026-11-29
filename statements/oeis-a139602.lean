import Mathlib

/-!
# A139602: Least prime centers of symmetric prime pairs

Source: https://oeis.org/A139602
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a139602

/-- Dickson's conjecture for a finite family of linear forms a*t+b with positive
slope and no fixed prime divisor of their product. Translating t makes all
intercepts nonnegative without changing the conjecture. -/
def Dickson : Prop :=
  ∀ F : Finset (ℕ × ℕ), (∀ f ∈ F, 0 < f.1) →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬ q ∣ f.1 * t + f.2) →
    ∀ B : ℕ, ∃ t > B, ∀ f ∈ F, (f.1 * t + f.2).Prime

/-- The worked examples and the PARI definition in A139602 put all pairs around p. -/
def centers (n : ℕ) : Set ℕ := {p | p.Prime ∧ (p - 6*n).Prime ∧ (p + 6*n).Prime ∧
  ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6*k).Prime ∧ (p + 6*k).Prime)}

/-- The sequence continues at every positive index if each required least prime exists. -/
theorem main : Dickson → ∀ n : ℕ, 0 < n → ∃ p, IsLeast (centers n) p := by
  sorry

end OMA.S_oeis_a139602
