import FormalConjectures.Wikipedia.PollocksConjecture

/-!
# PollocksConjecture.pollock_tetrahedral: split off the finite range

H1 is the conjecture for N ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, N > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R2

/-- The finite range N ≤ 300. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ f : Fin 5 → ℕ, N = ∑ i, PollocksConjecture.tetrahedral (f i)

/-- The open part: N > 300. -/
def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ f : Fin 5 → ℕ, N = ∑ i, PollocksConjecture.tetrahedral (f i)

theorem main : H1 → H2 → type_of% @PollocksConjecture.pollock_tetrahedral := by
  intro h1 h2 N 
  rcases Nat.lt_or_ge 300 N with hN | hN
  · exact h2 N hN
  · exact h1 N  hN

end OMA.R_PollocksConjecture_pollock_tetrahedral_R2
