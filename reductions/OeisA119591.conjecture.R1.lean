import FormalConjectures.OEIS.«119591»

/-!
# OeisA119591.conjecture: split off the finite range

H1 is the conjecture for n ≤ 19, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 19.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA119591_conjecture_R1

/-- The finite range n ≤ 19. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 19 → ∃ k > 0, (2 * n ^ k - 1).Prime

/-- The open part: n > 19. -/
def H2 : Prop :=
  ∀ n : ℕ, 19 < n → ∃ k > 0, (2 * n ^ k - 1).Prime

theorem main : H1 → H2 → type_of% @OeisA119591.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 19 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA119591_conjecture_R1
