import Mathlib

/-!
# OEIS A166575: Primes p ≥ 5 with p ≥ prime(k) + prime(k+1) where prime(k) < p/2 < prime(k+1)

Source: https://oeis.org/A166575
Credit: Sudharsan Rajendiran

A166575 lists the primes `p ≥ 5` with the property: if `prime(k) < p/2 < prime(k+1)`, then
`p ≥ prime(k) + prime(k+1)`. Vladimir Shevelev conjectured that, with `A(x)` the number of terms
not exceeding `x`, `A(x) ~ pi(x)/2`.

Conventions: for a prime `p ≥ 5`, `p/2` is not an integer, so it lies strictly between a unique
pair of successive primes `q < r`; the condition `q < p/2 < r` is written `2 * q < p ∧ p < 2 * r`,
and successive means no prime lies strictly between `q` and `r`. The counting function is taken at
natural numbers `x`, and `~` is `Asymptotics.IsEquivalent Filter.atTop` over `ℝ`.
-/

namespace OMA.S_oeis_a166575

/-- Membership in A166575. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ ∀ q r : ℕ, q.Prime → r.Prime → (∀ m : ℕ, q < m → m < r → ¬ m.Prime) →
    2 * q < p → p < 2 * r → q + r ≤ p

/-- The counting function `A(x)`: the number of terms not exceeding `x`. -/
noncomputable def A (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ IsTerm p}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℕ => (A x : ℝ))
      (fun x : ℕ => (Nat.primeCounting x : ℝ) / 2) := by
  sorry

end OMA.S_oeis_a166575
