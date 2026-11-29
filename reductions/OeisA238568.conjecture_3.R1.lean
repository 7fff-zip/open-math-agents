import FormalConjectures.OEIS.«238568»

/-!
# OeisA238568.conjecture_3: split off the finite range

H1 is the conjecture for n ≤ 100, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA238568_conjecture_3_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 100 → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n ^ 2 + Nat.primeCounting (k * n) - 1)

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n ^ 2 + Nat.primeCounting (k * n) - 1)

theorem main : H1 → H2 → type_of% @OeisA238568.conjecture_3 := by
  intro h1 h2 n hy0
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hN

end OMA.R_OeisA238568_conjecture_3_R1
