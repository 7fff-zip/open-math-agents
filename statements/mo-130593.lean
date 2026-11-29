import Mathlib

/-! MathOverflow 130593. Write N=b*m and label the m draw positions in each
batch. Every configuration of k black positions has the same probability.
The numerator is one coefficient of a power of a truncated binomial. -/
namespace OMA.S_mo_130593

def layouts (b m k t : ℕ) : ℕ :=
  ∑ x : Fin b → Finset (Fin m),
    if (∑ i, (x i).card) = k ∧ (∀ i, (x i).card < t) then 1 else 0

noncomputable def batch (m t : ℕ) : PowerSeries ℕ :=
  ∑ j ∈ Finset.range t, PowerSeries.monomial j (m.choose j)

theorem main : ∀ (b m k t : ℕ), 0 < m → k ≤ b*m →
    ((layouts b m k t : ℚ) / layouts b m k (m+1) =
      ((PowerSeries.coeff k ((batch m t)^b) : ℕ) : ℚ) / (b*m).choose k) ∧
    (∀ z : ℕ, layouts b m k t * z^k ≤
      (∑ j ∈ Finset.range t, m.choose j * z^j)^b) := by sorry

end OMA.S_mo_130593
