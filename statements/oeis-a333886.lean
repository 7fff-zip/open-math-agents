import Mathlib

/-!
# OEIS A333886: 4 x 4 symmetric matrices with equal line sums up to row/column permutations

Source: https://oeis.org/A333886
Credit: @max-otc

Claim: the generating function of a(n) (offset 0) equals the stated rational function.
Convention: a(n) counts symmetric 4x4 matrices over ℕ with all row and column sums n, modulo
M ~ M' iff M' i j = M (p i) (q j) for independent permutations p, q (this gives a(1)=1, a(2)=5).
The claim is stated as (series of a) * denominator = numerator in PowerSeries ℚ.
-/

namespace OMA.S_oeis_a333886

/-- Symmetric 4x4 natural matrices with all row and column sums equal to n. -/
def Mat (n : ℕ) : Type :=
  {M : Matrix (Fin 4) (Fin 4) ℕ // M.IsSymm ∧ (∀ i, ∑ j, M i j = n) ∧ ∀ j, ∑ i, M i j = n}

/-- Equivalence by independent row and column permutations. -/
def Rel (n : ℕ) (A B : Mat n) : Prop :=
  ∃ p q : Equiv.Perm (Fin 4), ∀ i j, B.1 i j = A.1 (p i) (q j)

/-- Number of classes (A333886). -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Quot (Rel n))

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ))) *
      ((1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) ^ 2
        * (1 - PowerSeries.X ^ 4))
    = 1 - 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3
      + 9 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + 12 * PowerSeries.X ^ 6
      + 6 * PowerSeries.X ^ 8 - PowerSeries.X ^ 9 + PowerSeries.X ^ 10 := by
  sorry

end OMA.S_oeis_a333886
