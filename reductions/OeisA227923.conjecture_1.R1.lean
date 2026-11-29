import FormalConjectures.OEIS.«227923»

/-!
# OeisA227923.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA227923_conjecture_1_R1

/-- The finite range n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 300 → OeisA227923.a n > 0

/-- The open part: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → OeisA227923.a n > 0

theorem main : H1 → H2 → type_of% @OeisA227923.conjecture_1 := by
  intro h1 h2 n h0
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n h0 hN

end OMA.R_OeisA227923_conjecture_1_R1
