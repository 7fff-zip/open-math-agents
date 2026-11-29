import FormalConjectures.Wikipedia.Firoozbakht

/-!
# Firoozbakht's conjecture: split off the first fifty indices

H1 is the inequality `p_{n+1}^{1/(n+2)} < p_n^{1/(n+1)}` for the indices `n < 50` (primes up to
233), a finite verification: it is equivalent to the integer inequality
`p_{n+1}^{n+1} < p_n^{n+2}`, checked against the table of the first 51 primes.
H2 is the conjecture for `n ≥ 50` (verified numerically far beyond, open in general).
-/

-- Credit: @dogaozden

open Real

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R1

/-- The indices below fifty. -/
def H1 : Prop := ∀ n : ℕ, n < 50 →
    Firoozbakht.firoozbakhtSeq (n + 1) < Firoozbakht.firoozbakhtSeq n

/-- The open part: indices from fifty on. -/
def H2 : Prop := ∀ n : ℕ, 50 ≤ n →
    Firoozbakht.firoozbakhtSeq (n + 1) < Firoozbakht.firoozbakhtSeq n

theorem main : H1 → H2 → type_of% @Firoozbakht.firoozbakht_conjecture := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 50 with hn | hn
  · exact h1 n hn
  · exact h2 n hn

end OMA.R_Firoozbakht_firoozbakht_conjecture_R1
