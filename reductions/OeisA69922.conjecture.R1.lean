import FormalConjectures.OEIS.«69922»

/-!
# OeisA69922.conjecture: split off the finite range

H1 is the conjecture for n ≤ 9, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 9.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA69922_conjecture_R1

/-- The finite range n ≤ 9. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 9 → 1 ≤ OeisA69922.a n

/-- The open part: n > 9. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → 1 ≤ OeisA69922.a n

theorem main : H1 → H2 → type_of% @OeisA69922.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 9 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA69922_conjecture_R1
