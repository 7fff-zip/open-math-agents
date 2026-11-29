import FormalConjectures.OEIS.«214497»

/-!
# OeisA214497.conjecture: split off the finite range

H1 is the conjecture for n ≤ 11, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 11.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA214497_conjecture_R1

/-- The finite range n ≤ 11. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 11 → (OeisA214497.a n).isSome

/-- The open part: n > 11. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → (OeisA214497.a n).isSome

theorem main : H1 → H2 → type_of% @OeisA214497.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 11 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA214497_conjecture_R1
