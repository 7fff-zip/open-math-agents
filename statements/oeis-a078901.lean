import Mathlib

/-!
# A078901: Generalized Fermat numbers of the form (k+1)^2^m + k^2^m, with m>1.

Source: https://oeis.org/A078901
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a078901

/-- Generalized Fermat number with base k and exponent index m (OEIS A078901). -/
def genFermat (k m : ℕ) : ℕ := (k + 1) ^ (2 ^ m) + k ^ (2 ^ m)

theorem main :
    (∀ k : ℕ, 1 ≤ k → ∀ m n : ℕ, 1 < m → 1 < n → m ≠ n →
      Nat.Coprime (genFermat k m) (genFermat k n)) ∧
    (∃ k m : ℕ, 1 < k ∧ 1 < m ∧ ¬ Squarefree (genFermat k m)) := by
  sorry

end OMA.S_oeis_a078901
