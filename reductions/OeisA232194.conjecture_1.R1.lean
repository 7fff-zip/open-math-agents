import FormalConjectures.OEIS.«232194»

/-!
# OeisA232194.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 120, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 120.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA232194_conjecture_1_R1

/-- The finite range n ≤ 120. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≤ 120 → OeisA232194.a n > 0

/-- The open part: n > 120. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → OeisA232194.a n > 0

theorem main : H1 → H2 → type_of% @OeisA232194.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 120 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA232194_conjecture_1_R1
