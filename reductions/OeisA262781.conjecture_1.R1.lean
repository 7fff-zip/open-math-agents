import FormalConjectures.OEIS.«262781»

/-!
# OeisA262781.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 150, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 150.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA262781_conjecture_1_R1

/-- The finite range n ≤ 150. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 150 → 0 < OeisA262781.a n

/-- The open part: n > 150. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0 < OeisA262781.a n

theorem main : H1 → H2 → type_of% @OeisA262781.conjecture_1 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 150 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA262781_conjecture_1_R1
