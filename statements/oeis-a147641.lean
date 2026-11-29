import Mathlib

/-!
# A147641: Larger summands of abc record triples with sums restricted to powers of 23.

Source: https://oeis.org/A147641
Credit: @Aryan-Poonacha

A147642 searches coprime triples 0 < a < b, a + b = 23^e in increasing
order of their sums. A record maximizes the merit at its sum and strictly
exceeds all merits at smaller admitted sums.
-/

namespace OMA.S_oeis_a147641

noncomputable def merit (a b : ℕ) : ℝ :=
  Real.log (a + b : ℕ) / Real.log (UniqueFactorizationMonoid.radical (a * b * (a + b)) : ℕ)

def abcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {z : ℕ × ℕ | 0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧
      1 + ε < merit z.1 z.2}.Finite

def admitted (a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a.Coprime b ∧ ∃ e : ℕ, 0 < e ∧ a + b = 23 ^ e

def record (a b : ℕ) : Prop :=
  admitted a b ∧
  (∀ i j, admitted i j → i + j = a + b → merit i j ≤ merit a b) ∧
  (∀ i j, admitted i j → i + j < a + b → merit i j < merit a b)

theorem main : abcConjecture → {b : ℕ | ∃ a : ℕ, record a b}.Finite := by
  sorry

end OMA.S_oeis_a147641
