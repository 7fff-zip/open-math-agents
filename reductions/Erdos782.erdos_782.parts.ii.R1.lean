import FormalConjectures.ErdosProblems.«782»

/-!
# Erdős Problem 782 (ii): split off the Hilbert cubes of dimension at most 3

Squares containing Hilbert cubes of dimension at most 3 is known: dimensions 0, 1 and 2 are
elementary, and Bremner, Elsholtz and Ulas [BEU26] showed that there are infinitely many
Hilbert cubes of dimension 3 in the squares (a single explicit cube suffices here). H1 records
these dimensions; H2 is the open part, dimension at least 4, where Solymosi conjectured the
answer is no.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos782_erdos_782_parts_ii_R1

open Erdos782

/-- Hilbert cubes of squares exist in every dimension d ≤ 3. -/
def H1 : Prop :=
  ∀ d : ℕ, d ≤ 3 → ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}

/-- Hilbert cubes of squares exist in every dimension d ≥ 4. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}

theorem main : H1 → H2 → type_of% @Erdos782.erdos_782.parts.ii := by
  intro h1 h2 d
  rcases Nat.lt_or_ge d 4 with hd | hd
  · exact h1 d (by omega)
  · exact h2 d hd

end OMA.R_Erdos782_erdos_782_parts_ii_R1
