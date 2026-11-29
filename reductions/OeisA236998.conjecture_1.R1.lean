import FormalConjectures.OEIS.«236998»

/-!
# OeisA236998.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 100, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA236998_conjecture_1_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 100 → 0 < OeisA236998.a n

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 0 < OeisA236998.a n

theorem main : H1 → H2 → type_of% @OeisA236998.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA236998_conjecture_1_R1
