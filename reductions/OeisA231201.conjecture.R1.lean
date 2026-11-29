import FormalConjectures.OEIS.«231201»

/-!
# OeisA231201.conjecture: split off the finite range

H1 is the conjecture for n ≤ 60, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA231201_conjecture_R1

/-- The finite range n ≤ 60. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → OeisA231201.A n

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → OeisA231201.A n

theorem main : H1 → H2 → type_of% @OeisA231201.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 60 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA231201_conjecture_R1
