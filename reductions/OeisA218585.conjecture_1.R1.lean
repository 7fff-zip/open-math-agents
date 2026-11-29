import FormalConjectures.OEIS.«218585»

/-!
# OeisA218585.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA218585_conjecture_1_R1

/-- The finite range n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 8 → n ≤ 300 → 0 < OeisA218585.a n

/-- The open part: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 0 < OeisA218585.a n

theorem main : H1 → H2 → type_of% @OeisA218585.conjecture_1 := by
  intro h1 h2 n hy0 hy1
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hy1 hN

end OMA.R_OeisA218585_conjecture_1_R1
