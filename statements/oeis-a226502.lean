import Mathlib

/-!
# OEIS A226502: P(n+1)P(n+3) - P(n)P(n+2)

Source: https://oeis.org/A226502
Credit: Sudharsan Rajendiran

With P(k) the k-th prime (P(1) = 2), a(n) = P(n+1)P(n+3) - P(n)P(n+2) (offset 1). Charles R
Greathouse IV (Jun 2013) wrote: a(n) >> n log n and this is probably sharp: on Dickson's conjecture
there are infinitely many a(n) < k n log n for any k > 4; on Cramér's conjecture a(n) = O(n log^3 n);
unconditionally a(n) << n^1.525 log n. We state the first three claims as a conjunction; the last
one is asserted as an unconditional theorem (not a conjecture) and is omitted here.

Conventions: P(k) = `Nat.nth Nat.Prime (k - 1)`; a(n) is computed in `ℤ`; log is the natural
logarithm. Dickson's conjecture is the prime k-tuple conjecture in Dickson's form. Cramér's
conjecture is taken in the form P(m+1) - P(m) = O(log^2 P(m)), i.e. there is C with
P(m+1) - P(m) <= C (log P(m))^2 for all m >= 1. The bound a(n) >> n log n is read as: there is
c > 0 with a(n) >= c n log n for all n >= 1.
-/

namespace OMA.S_oeis_a226502

/-- The prime k-tuple conjecture (Dickson's form). -/
def PrimeKTuple : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

/-- P(k): the k-th prime, 1-indexed (P(1) = 2). -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- Cramér's conjecture: prime gaps are O(log^2 p). -/
def Cramer : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ((P (m + 1) : ℝ) - P m) ≤ C * Real.log (P m) ^ 2

/-- A226502(n) = P(n+1)P(n+3) - P(n)P(n+2). -/
noncomputable def a (n : ℕ) : ℤ :=
  (P (n + 1) : ℤ) * P (n + 3) - (P n : ℤ) * P (n + 2)

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * n * Real.log n ≤ (a n : ℝ)) ∧
    (PrimeKTuple → ∀ k : ℝ, 4 < k →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (a n : ℝ) < k * n * Real.log n}) ∧
    (Cramer → Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.log n ^ 3)) := by
  sorry

end OMA.S_oeis_a226502
