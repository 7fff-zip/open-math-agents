import FormalConjectures.OEIS.«262880»

/-!
# OeisA262880.conjecture_1: split off the finite range

H1 is part (i) of the conjecture for 0 < n ≤ 60 (a finite computation, checked with explicit
witnesses for each of the 18 coefficient pairs). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA262880_conjecture_1_R2

/-- The finite range 0 < n ≤ 60. -/
def H1 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs1 → ∀ n : ℕ, 0 < n → n ≤ 60 →
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs1 → ∀ n : ℕ, 60 < n →
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

theorem main : H1 → H2 → type_of% @OeisA262880.conjecture_1 := by
  intro h1 h2 p hp n hn
  rcases Nat.lt_or_ge 60 n with hN | hN
  · exact h2 p hp n hN
  · exact h1 p hp n hn hN

end OMA.R_OeisA262880_conjecture_1_R2
