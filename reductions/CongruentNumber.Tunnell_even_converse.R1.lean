import FormalConjectures.Wikipedia.CongruentNumber

/-!
# Converse of Tunnell's theorem (even case): split off `n < 127`

H1 is the even converse of Tunnell's theorem for `n < 127`: every even squarefree `n < 127` satisfying
Tunnell's counting criterion is a congruent number. This is a finite verification: for each such `n`
either the criterion fails (the representation counts are computed exactly) or an explicit rational
right triangle of area `n` is exhibited (rational points on `y^2 = x^3 - n^2 x`). H2 is the rest.
-/

-- Credit: @dogaozden

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1

/-- The converse for `n < 127`. -/
def H1 : Prop := ∀ n : ℕ, n < 127 → Squarefree n → Even n → 2 * (CongruentNumber.C n).ncard = (CongruentNumber.D n).ncard →
    CongruentNumber.congruentNumber n

/-- The open part: `n ≥ 127`. -/
def H2 : Prop := ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n → 2 * (CongruentNumber.C n).ncard = (CongruentNumber.D n).ncard →
    CongruentNumber.congruentNumber n

theorem main : H1 → H2 → type_of% @CongruentNumber.Tunnell_even_converse := by
  intro h1 h2 n hsqf hpar hc
  rcases Nat.lt_or_ge n 127 with h | h
  · exact h1 n h hsqf hpar hc
  · exact h2 n h hsqf hpar hc

end OMA.R_CongruentNumber_Tunnell_even_converse_R1
