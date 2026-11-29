import Mathlib

/-!
# A251724: The monotonicity assumption on A054272.

Source: https://oeis.org/A251724
Credit: @Aryan-Poonacha

The OEIS comment says that either Legendre's conjecture or Brocard's
conjecture implies that the prime counts on [p,p^2] are nondecreasing
as p runs through the primes. Nat.nth numbers the primes starting at zero.
Brocard's bound of four starts at the pair 3,5.
-/

namespace OMA.S_oeis_a251724

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def legendre : Prop :=
  ∀ m : ℕ, 0 < m → ∃ r : ℕ, r.Prime ∧ m^2 < r ∧ r < (m+1)^2

def brocard : Prop :=
  ∀ i : ℕ, 0 < i →
    4 ≤ ((Finset.Ioo ((primeAt i)^2) ((primeAt (i+1))^2)).filter Nat.Prime).card

theorem main : (legendre ∨ brocard) →
    Monotone (fun i : ℕ => ((Finset.Icc (primeAt i) ((primeAt i)^2)).filter Nat.Prime).card) := by
  sorry

end OMA.S_oeis_a251724
