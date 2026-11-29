import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin

/-!
Source: https://mathoverflow.net/questions/331354

For integer polynomials in an unrestricted finite number of variables,
the proposed special case is equivalent to the ordinary abc conjecture.
Primitive positive triples are obtained by dividing out a common positive
factor, and the quality condition is expressed without logarithms.
-/
namespace OMA.S_mo_331354

open MvPolynomial

def HighQuality (ε : ℝ) (u : Fin 3 → ℕ) : Prop :=
  0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 = u 2 ∧ (u 0).Coprime (u 1) ∧
    (↑(∏ p ∈ (u 0 * u 1 * u 2).primeFactors, p) : ℝ) ^ (1 + ε) < (u 2 : ℝ)

def OrdinaryABC : Prop := ∀ ε : ℝ, 0 < ε → {u | HighQuality ε u}.Finite

def Realized {n : ℕ} (A B C F : MvPolynomial (Fin n) ℤ) (u : Fin 3 → ℕ) : Prop :=
  ∃ (x : Fin n → ℤ) (d : ℕ), 0 < d ∧ eval x F = 0 ∧
    eval x A = (d : ℤ) * (u 0 : ℤ) ∧
    eval x B = (d : ℤ) * (u 1 : ℤ) ∧
    eval x C = (d : ℤ) * (u 2 : ℤ)

def VarietyABC : Prop :=
  ∀ (n : ℕ) (A B C F : MvPolynomial (Fin n) ℤ),
    A + B = C + F → {x | eval x F = 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → {u | HighQuality ε u ∧ Realized A B C F u}.Finite

theorem main : OrdinaryABC ↔ VarietyABC := by sorry

end OMA.S_mo_331354
