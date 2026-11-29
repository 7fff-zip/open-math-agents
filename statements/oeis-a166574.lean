import Mathlib

/-!
# OEIS A166574: Primes p + k with p < k ≤ q for successive primes p, q

Source: https://oeis.org/A166574
Credit: Sudharsan Rajendiran

A166574 lists the numbers `r` such that, for some pair of successive primes `p < q` and some
number `k` with `p < k ≤ q`, `r = p + k` is a prime. (Old definition: primes `r ≥ 5` such that if
`prime(k) < r/2 < prime(k+1)` then `r ≤ prime(k) + prime(k+1)`.) Vladimir Shevelev conjectured
that, with `A(x)` the number of terms not exceeding `x`, `A(x) ~ pi(x)/2`.

Conventions: successive primes `p < q` means no prime lies strictly between them; the counting
function is taken at natural numbers `x`, and `~` is `Asymptotics.IsEquivalent Filter.atTop` over
`ℝ`.
-/

namespace OMA.S_oeis_a166574

/-- Membership in A166574: `r = p + k` is prime for successive primes `p < q` and `p < k ≤ q`. -/
def IsTerm (r : ℕ) : Prop :=
  ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ (∀ m : ℕ, p < m → m < q → ¬ m.Prime) ∧
    p < k ∧ k ≤ q ∧ r = p + k ∧ r.Prime

/-- The counting function `A(x)`: the number of terms not exceeding `x`. -/
noncomputable def A (x : ℕ) : ℕ := Set.ncard {r : ℕ | r ≤ x ∧ IsTerm r}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℕ => (A x : ℝ))
      (fun x : ℕ => (Nat.primeCounting x : ℝ) / 2) := by
  sorry

end OMA.S_oeis_a166574
