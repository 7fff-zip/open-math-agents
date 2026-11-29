import Mathlib

/-!
# OEIS A288209: k such that prime(k) * prime(k+1) mod prime(k+2) is odd

Source: https://oeis.org/A288209
Credit: Sudharsan Rajendiran

A288209 lists the `k ≥ 1` such that `prime(k) * prime(k+1) mod prime(k+2)` is odd (known terms
1, 2, 5, 7, 10, 14, 15, 23, 29, 46, 61). Robert Israel remarked (Jun 19 2017) that Cramér's
conjecture implies the sequence is finite. We state this implication, with Cramér's conjecture
in the form `prime(n+1) - prime(n) = O((log prime(n))^2)`.

Conventions: `prime(k) = Nat.nth Nat.Prime (k - 1)` (so `prime(1) = 2`); the hypothesis is
`Asymptotics.IsBigO` along `Filter.atTop`, in `ℝ`.
-/

namespace OMA.S_oeis_a288209

/-- The k-th prime, 1-indexed. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- Cramér's conjecture: `prime(n+1) - prime(n) = O((log prime(n))^2)`. -/
def CramerConjecture : Prop :=
  Asymptotics.IsBigO Filter.atTop (fun n : ℕ => ((prime (n + 1) : ℝ) - prime n))
    (fun n : ℕ => Real.log (prime n) ^ 2)

theorem main :
    CramerConjecture →
      Set.Finite {k : ℕ | 1 ≤ k ∧ Odd ((prime k * prime (k + 1)) % prime (k + 2))} := by
  sorry

end OMA.S_oeis_a288209
