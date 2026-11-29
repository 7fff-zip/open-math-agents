import FormalConjectures.OEIS.«238585»

/-!
# OeisA238585.conjecture_3: split off the finite range

H1 is the conjecture for n ≤ 100, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA238585_conjecture_3_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≠ 9 → n ≤ 100 → ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)

theorem main : H1 → H2 → type_of% @OeisA238585.conjecture_3 := by
  intro h1 h2 n hy0 hy1
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hy1 hN

end OMA.R_OeisA238585_conjecture_3_R1
