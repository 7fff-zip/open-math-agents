import Mathlib

/-!
# OEIS A369228: Runs of every length on which i + Ω(i) is constant

Source: https://oeis.org/A369228

Ω counts prime factors with multiplicity. A run must stop at each end,
except on the left when it starts at 1. The source notes that the
existence of these least starts for every length follows from Dickson's
conjecture. This is the unconditional existence question.
-/

namespace OMA.S_oeis_a369228

def shiftedOmega (i : ℕ) : ℕ := i + i.primeFactorsList.length

def StartsRun (length i : ℕ) : Prop :=
  0 < i ∧
    (∀ j < length, shiftedOmega (i + j) = shiftedOmega i) ∧
    (i = 1 ∨ shiftedOmega (i - 1) ≠ shiftedOmega i) ∧
    shiftedOmega (i + length) ≠ shiftedOmega i

theorem main :
    ∀ length : ℕ, 0 < length → ∃ i : ℕ, IsLeast {j | StartsRun length j} i := by
  sorry

end OMA.S_oeis_a369228
