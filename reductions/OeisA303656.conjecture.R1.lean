import FormalConjectures.OEIS.«303656»

/-!
# OeisA303656.conjecture: split off the finite range

H1 is the conjecture for n ≤ 500, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 500.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA303656_conjecture_R1

/-- The finite range n ≤ 500. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 500 → OeisA303656.A n

/-- The open part: n > 500. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → OeisA303656.A n

theorem main : H1 → H2 → type_of% @OeisA303656.conjecture := by
  intro h1 h2 n h0
  rcases Nat.lt_or_ge 500 n with hN | hN
  · exact h2 n hN
  · exact h1 n h0 hN

end OMA.R_OeisA303656_conjecture_R1
