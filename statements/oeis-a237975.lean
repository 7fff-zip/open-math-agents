import Mathlib

/-!
# A237975: Least square root of a twin-prime count at a multiple of n

Source: https://oeis.org/A237975
Credit: @Aryan-Poonacha

Both primes of a pair must be at most the bound, as in the source's
example for n = 7. The hypothesis reproduces parts (i) and (ii) of the
conjecture in https://oeis.org/A237840.
-/

namespace OMA.S_oeis_a237975

def twinCount (b : ℕ) : ℕ :=
  ((Finset.range b).filter (fun p => p.Prime ∧ (p + 2).Prime ∧ p + 2 ≤ b)).card

def sophieCount (b : ℕ) : ℕ :=
  ((Finset.range b).filter (fun p => p.Prime ∧ (2 * p + 1).Prime ∧ 2 * p + 1 ≤ b)).card

noncomputable def squareMultipliers (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun k => IsSquare (twinCount (k * n)))

def sunConjecture : Prop :=
  (∀ n > 0, 0 < (squareMultipliers n).card) ∧
  (∀ n > 159, (squareMultipliers n).card ≠ 1) ∧
  ∀ n > 0, ∃ k ∈ Finset.Icc 1 n, IsSquare (sophieCount (k * n))

def candidate (n m : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 n, twinCount (k * n) = m ^ 2

theorem main : sunConjecture → ∀ n > 0, ∃ m, IsLeast {r | candidate n r} m := by
  sorry

end OMA.S_oeis_a237975
