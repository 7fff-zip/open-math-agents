import FormalConjectures.OEIS.«242775»

/-!
# OeisA242775.conjecture: split off the finite range

H1 is the conjecture for n ≤ 30, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 30.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA242775_conjecture_R1

/-- The finite range n ≤ 30. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 30 → 0 < OeisA242775.a n

/-- The open part: n > 30. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → 0 < OeisA242775.a n

theorem main : H1 → H2 → type_of% @OeisA242775.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 30 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA242775_conjecture_R1
