import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Function.Iterate

/-!
# A327967: Record positions for the tamed arithmetic derivative

Source: https://oeis.org/A327967 (Antti Karttunen)
Credit: @Alienchisel

A327966 gives the first time the tamed arithmetic derivative reaches
zero, or -1 when it never reaches zero. A327967 lists the indices of
strict records in those stopping times, with the initial record at 0.
The conjecture says record n is the first index with stopping time n.
-/

namespace OMA.S_oeis_a327967

open scoped BigOperators

def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

def reducePrimeExponents (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % p)

/-- A327965, the tamed arithmetic derivative. -/
def step (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else reducePrimeExponents (arithmeticDerivative n)

/-- A327966, with -1 for trajectories that never reach zero. -/
noncomputable def stoppingTime (k : ℕ) : ℤ := by
  classical
  exact if h : ∃ t : ℕ, Nat.iterate step t k = 0 then (Nat.find h : ℤ) else -1

def IsRecord (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → stoppingTime j < stoppingTime k

theorem main : ∀ n : ℕ,
    IsLeast {k : ℕ | stoppingTime k = (n : ℤ)} (Nat.nth IsRecord n) := by
  sorry

end OMA.S_oeis_a327967
