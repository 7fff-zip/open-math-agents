import FormalConjectures.Wikipedia.RowlandSequence

/-!
# Rowland's conjecture: split off the odd primes up to 13

The odd primes 3, 5, 7, 11, 13 first occur as Rowland increments d(n) at n = 6, 5, 105, 11, 117
(a finite computation). H1 records them, H2 is the open part: every odd prime p > 13 occurs
(17 first appears at n = 242879; 31 and 41 have not been seen below n = 2·10^6).
-/

-- Credit: @dogaozden

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1

/-- The odd primes up to 13 occur as increments. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≤ 13 → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p

/-- The open part: every odd prime above 13 occurs. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 13 < p → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p

theorem main : H1 → H2 → type_of% @RowlandSequence.rowland_generates_all_odd_primes := by
  intro h1 h2 p hp hodd
  rcases Nat.lt_or_ge 13 p with h | h
  · exact h2 p hp hodd h
  · exact h1 p hp hodd h

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1
