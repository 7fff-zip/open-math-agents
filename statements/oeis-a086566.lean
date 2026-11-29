import Mathlib

/-!
# A086566: a(1)=2; for n>1, a(n) is the largest prime number m such that a(n-1)^(1/(n-1)) > m^(1/n).

Source: https://oeis.org/A086566
Credit: @Aryan-Poonacha

The index is shifted by one, so term k represents a(k+1).
The gap is compared with all prime choices for the next term that
satisfy the strict root inequality with the same preceding term.
The reference to Firoozbakht's conjecture is background.
-/

namespace OMA.S_oeis_a086566

def nextTerm (k p : ℕ) : ℕ :=
  Nat.findGreatest (fun m => Nat.Prime m ∧ m ^ (k + 1) < p ^ (k + 2)) (p ^ (k + 2))

def term : ℕ → ℕ
  | 0 => 2
  | k + 1 => nextTerm k (term k)

noncomputable def rootAt (k p : ℕ) : ℝ := (p : ℝ) ^ (1 / ((k : ℝ) + 1))

theorem main :
    StrictAnti (fun k => rootAt k (term k)) ∧
    (∀ k m, Nat.Prime m → rootAt (k + 1) m < rootAt k (term k) →
      (m : ℤ) - term k ≤ (term (k + 1) : ℤ) - term k) ∧
    (∃ k m, Nat.Prime m ∧ rootAt (k + 1) m < rootAt k (Nat.nth Nat.Prime k) ∧
      (Nat.nth Nat.Prime (k + 1) : ℤ) - Nat.nth Nat.Prime k < (m : ℤ) - Nat.nth Nat.Prime k) := by
  sorry

end OMA.S_oeis_a086566
