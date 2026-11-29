import Mathlib

/-!
# OEIS A302659: Permutations from alternating digit sums of successive products

Source: https://oeis.org/A302659

For each base at least 2, take the least unused positive entry for
which the product with the preceding entry has alternating digit sum
zero. Lean's digit lists start at the units digit.
-/

namespace OMA.S_oeis_a302659

def alternatingDigitSum (base n : ℕ) : ℤ :=
  (Nat.digits base n).foldr (fun d acc => (d : ℤ) - acc) 0

def Eligible (base : ℕ) (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ alternatingDigitSum base (a n * m) = 0

theorem main :
    ∀ base : ℕ, 2 ≤ base →
      ∃ a : ℕ → ℕ, a 0 = 1 ∧
        (∀ n, IsLeast {m | Eligible base a n m} (a (n + 1))) ∧
        ∀ m : ℕ, 0 < m → ∃! n, a n = m := by
  sorry

end OMA.S_oeis_a302659
