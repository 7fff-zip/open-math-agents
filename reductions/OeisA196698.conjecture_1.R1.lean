import FormalConjectures.OEIS.«196698»

/-!
# OeisA196698.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 14, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 14.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA196698_conjecture_1_R1

/-- The finite range n ≤ 14. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 → 0 < OeisA196698.a n

/-- The open part: n > 14. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 < n → 0 < OeisA196698.a n

theorem main : H1 → H2 → type_of% @OeisA196698.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 14 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA196698_conjecture_1_R1
