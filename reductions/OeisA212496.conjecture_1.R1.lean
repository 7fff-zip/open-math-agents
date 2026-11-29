import FormalConjectures.OEIS.«212496»

/-!
# OeisA212496.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 80, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 80.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212496_conjecture_1_R1

/-- The finite range n ≤ 80. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 80 → 0 < OeisA212496.a n

/-- The open part: n > 80. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → 0 < OeisA212496.a n

theorem main : H1 → H2 → type_of% @OeisA212496.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 80 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA212496_conjecture_1_R1
