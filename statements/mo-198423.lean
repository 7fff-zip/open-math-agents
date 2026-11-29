import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A binomial inequality for square matrices with constant margins

Navin K. asks for a lower bound on a sum over nonnegative integer matrices dominated
entrywise by a fixed matrix. The exponent `2k - k²` is signed.

[MathOverflow question 198423](https://mathoverflow.net/questions/198423)

Credit: @caprest
-/

namespace OMA.S_mo_198423

open scoped BigOperators

/-- Every row and every column sums to the same prescribed value. -/
def hasMargins {k : ℕ} (m : ℕ) (A : Fin k → Fin k → ℕ) : Prop :=
  (∀ i, (∑ j, A i j) = m) ∧ ∀ j, (∑ i, A i j) = m

/-- An entry in a nonnegative row of sum `m` lies between `0` and `m`, inclusive. -/
noncomputable def lowerMatrices {k : ℕ} (m : ℕ) (B : Fin k → Fin k → ℕ) :
    Finset (Fin k → Fin k → Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun A =>
    hasMargins m (fun i j => (A i j).val) ∧ ∀ i j, (A i j).val ≤ B i j

theorem main : ∀ k M N : ℕ, 0 < k → 0 < M → M < N →
    ∀ B : Fin k → Fin k → ℕ, hasMargins N B →
    (N.choose M : ℚ) ^ (2 * (k : ℤ) - (k : ℤ) ^ 2) ≤
      ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
        ((B i j).choose (A i j).val : ℚ) / ((N - B i j).choose (M - (A i j).val) : ℚ) := by
  sorry

end OMA.S_mo_198423
