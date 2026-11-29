import Mathlib

/-!
# OEIS A104157: smallest of n^2 consecutive primes forming a magic square of least constant

Source: https://oeis.org/A104157

Credit: @max-otc

Conjecture (Max Alekseyev): for n > 4, a(n) = prime(s), where s > 1 is the smallest integer such that
(sum_{i=s..s+n^2-1} prime(i))/n is an integer of the same parity as n.
Conventions: offset 1. Primes are indexed from 0 via Nat.nth Nat.Prime, so prime(s) = nth Prime (s-1).
The window starts at 0-indexed k = s-1, so s > 1 means 1 ≤ k. Since the window sum increases with k,
the least magic constant corresponds to the least k admitting a magic square. a(n) = 0 if no window works.
-/

namespace OMA.S_oeis_a104157

/-- There is an n×n magic square (distinct entries, equal row, column and both diagonal sums)
whose entries are exactly the n^2 consecutive primes starting at 0-indexed prime k. -/
def IsMagic (n k : ℕ) : Prop :=
  ∃ f : Fin n → Fin n → ℕ,
    Function.Injective (fun p : Fin n × Fin n => f p.1 p.2) ∧
    (∀ i j, ∃ t < n ^ 2, f i j = Nat.nth Nat.Prime (k + t)) ∧
    ∃ S : ℕ,
      (∀ i, ∑ j, f i j = S) ∧ (∀ j, ∑ i, f i j = S) ∧
      (∑ i, f i i = S) ∧ (∑ i, f i (Fin.rev i) = S)

/-- A104157: smallest prime of the least-constant magic square of n^2 consecutive primes, else 0. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if ∃ k, IsMagic n k then Nat.nth Nat.Prime (sInf {k | IsMagic n k}) else 0

/-- Sum of the n^2 consecutive primes starting at 0-indexed prime k. -/
noncomputable def winSum (n k : ℕ) : ℕ := ∑ t ∈ Finset.range (n ^ 2), Nat.nth Nat.Prime (k + t)

theorem main : ∀ n : ℕ, 4 < n →
    a n = Nat.nth Nat.Prime
      (sInf {k : ℕ | 1 ≤ k ∧ n ∣ winSum n k ∧ (winSum n k / n) % 2 = n % 2}) := by
  sorry

end OMA.S_oeis_a104157
