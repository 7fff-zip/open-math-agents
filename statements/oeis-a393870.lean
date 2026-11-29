import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Ring.Parity

/-!
# Integrality and parity of Hanna's functional-iteration series
Source: https://oeis.org/A393870 (Paul D. Hanna, April 2026)
Credit: @NOELOO6

The original series starts x+x². Its k-th iterate is composition k
times, with x as the zeroth iterate. For every positive n the coefficient
in degree n+2 of the 2ⁿ-th iterate is n·2ⁿ times that in degree n+1.
The conjecture is that its rational coefficients are integers. The
companion observation says every coefficient at a positive index is odd.
Existence and uniqueness are included.
-/
namespace OMA.S_oeis_a393870
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def iterate (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => X
  | k+1 => subst f (iterate f k)

def Tangent (f : R⟦X⟧) : Prop := constantCoeff f=0 ∧ coeff 1 f=1

def Defines (f : R⟦X⟧) : Prop :=
  Tangent f ∧ coeff 2 f=1 ∧ ∀ n : ℕ, 0 < n →
  coeff (n+2) (iterate f (2^n))=(n:R)*2^n*coeff (n+1) (iterate f (2^n))

theorem main : (∃! f : ℚ⟦X⟧, Defines f) ∧
    ∀ f : ℚ⟦X⟧, Defines f → ∀ k : ℕ, ∃ z : ℤ, Odd z ∧ coeff (k+1) f=(z:ℚ) := by
  sorry

end
end OMA.S_oeis_a393870
