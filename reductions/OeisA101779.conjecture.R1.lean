import FormalConjectures.OEIS.«101779»

/-!
# OeisA101779.conjecture: split off the finite range

H1 is the conjecture for n ≤ 6, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 6.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA101779_conjecture_R1

/-- The finite range n ≤ 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ k : ℕ, OeisA101779.Ak n k

/-- The open part: n > 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ k : ℕ, OeisA101779.Ak n k

theorem main : H1 → H2 → type_of% @OeisA101779.conjecture := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 6 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA101779_conjecture_R1
