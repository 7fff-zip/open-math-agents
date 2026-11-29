import FormalConjectures.OEIS.«234360»

/-!
# OeisA234360.conjecture_3: split off the finite range

H1 is the conjecture for n ≤ 60, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA234360_conjecture_3_R1

/-- The finite range n ≤ 60. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)

theorem main : H1 → H2 → type_of% @OeisA234360.conjecture_3 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 60 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA234360_conjecture_3_R1
