import FormalConjectures.OEIS.«234246»

/-!
# OeisA234246.conjecture_6: split off the finite range

H1 is the conjecture for n ≤ 100, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA234246_conjecture_6_R2

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≠ 10 → n ≠ 19 → n ≤ 100 → ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ, k.totient + (n - k).totient = m * (m + 1)

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ, k.totient + (n - k).totient = m * (m + 1)

theorem main : H1 → H2 → type_of% @OeisA234246.conjecture_6 := by
  intro h1 h2 n hy0 hy1 hy2
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 n hN
  · exact h1 n hy0 hy1 hy2 hN

end OMA.R_OeisA234246_conjecture_6_R2
