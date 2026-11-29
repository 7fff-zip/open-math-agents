import FormalConjectures.OEIS.«212496»

/-!
# OeisA212496.conjecture_2: split off the finite range

H1 is the conjecture for n ≤ 500, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 500.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212496_conjecture_2_R1

/-- The finite range n ≤ 500. -/
def H1 : Prop :=
  ∀ n : ℕ, 324 < n → n ≤ 500 → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)

/-- The open part: n > 500. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)

theorem main : H1 → H2 → type_of% @OeisA212496.conjecture_2 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 500 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA212496_conjecture_2_R1
