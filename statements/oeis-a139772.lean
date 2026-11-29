import Mathlib

/-!
# A139772: linear trimer coverings of a 3n × 3n square

Source: https://oeis.org/A139772
Credit: @max-otc

Claim: a(n) is the number of tilings of the 3n × 3n square by I-trominoes (1×3 or 3×1). The statement is the conjunction of the bound a(n) ≤ 162^(n^2) for n ≥ 1 and the conjecture a(n) ~ α·β^n·γ^(n^2) with 0.933 < α < 0.979, 0.4619 < β < 0.4696, 4.1691 < γ < 4.1739.
Conventions: offset 1; a placement (i, j, b) has b = false for a vertical tile covering (i,j),(i+1,j),(i+2,j) and b = true for a horizontal tile covering (i,j),(i,j+1),(i,j+2); a tiling is a set of placements inside the square covering every cell exactly once.
Not stated here: the weaker four-colour-theorem bound a(n) ≤ 4^((3n)^2) (it follows from the 162 bound) and the remark about similarity to A004003.
-/

namespace OMA.S_oeis_a139772

/-- Cells covered by a placement (i, j, b). -/
def cells (p : ℕ × ℕ × Bool) : Finset (ℕ × ℕ) :=
  if p.2.2 then {(p.1, p.2.1), (p.1, p.2.1 + 1), (p.1, p.2.1 + 2)}
  else {(p.1, p.2.1), (p.1 + 1, p.2.1), (p.1 + 2, p.2.1)}

/-- All placements of an I-tromino fully inside the 3n × 3n square. -/
noncomputable def placements (n : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range (3 * n) ×ˢ Finset.range (3 * n) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun p => ∀ c ∈ cells p, c.1 < 3 * n ∧ c.2 < 3 * n)

/-- Number of tilings of the 3n × 3n square by I-trominoes. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((placements n).powerset.filter (fun S =>
    ∀ c ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n),
      (S.filter (fun p => c ∈ cells p)).card = 1)).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≤ 162 ^ (n ^ 2)) ∧
    ∃ α β γ : ℝ, 0.933 < α ∧ α < 0.979 ∧ 0.4619 < β ∧ β < 0.4696 ∧
      4.1691 < γ ∧ γ < 4.1739 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => α * β ^ n * γ ^ (n ^ 2)) := by
  sorry

end OMA.S_oeis_a139772
