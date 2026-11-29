import FormalConjectures.OEIS.«93818»

/-!
# OeisA93818.conjecture: split off the finite range

H1 is the conjecture for p ≤ 13, which is a finite computation (checked with explicit
witnesses). H2 is the open part, p > 13.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA93818_conjecture_R1

/-- The finite range p ≤ 13. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 13 → ∃ n > 0, OeisA93818.a n = p

/-- The open part: p > 13. -/
def H2 : Prop :=
  ∀ p : ℕ, 13 < p → ∃ n > 0, OeisA93818.a n = p

theorem main : H1 → H2 → type_of% @OeisA93818.conjecture := by
  intro h1 h2 p hy0 hy1
  rcases Nat.lt_or_ge 13 p with hN | hN
  · exact h2 p hN
  · exact h1 p hy0 hy1 hN

end OMA.R_OeisA93818_conjecture_R1
