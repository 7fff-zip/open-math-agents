import FormalConjectures.OEIS.«255916»

/-!
# OeisA255916.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 40, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 40.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA255916_conjecture_1_R2

/-- The finite range n ≤ 40. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 40 → 0 < OeisA255916.a n

/-- The open part: n > 40. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → 0 < OeisA255916.a n

theorem main : H1 → H2 → type_of% @OeisA255916.conjecture_1 := by
  intro h1 h2 n 
  rcases Nat.lt_or_ge 40 n with hN | hN
  · exact h2 n hN
  · exact h1 n  hN

end OMA.R_OeisA255916_conjecture_1_R2
