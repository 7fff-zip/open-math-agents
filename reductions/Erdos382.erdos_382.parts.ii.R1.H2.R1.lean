import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1

/-!
# Erdős Problem 382 (ii), gaps at least 9: split off the gaps up to 12

H2 of `Erdos382.erdos_382.parts.ii.R1` asks for pairs with `LargestPrimeRepeated u v` and every gap `k ≥ 9`.
A pair with gap `g` witnesses every `k ≤ g`. A search over the windows around squares `p^2` of
primes (every other integer of the window must have all its prime factors below `p`) finds the
pair `[436502026483, 436502026495]` of gap 12: it contains `660683^2 = 436502026489`, and every other integer of the
interval has all its prime factors below `660683`. So H1, the gaps `9 ≤ k ≤ 12`, is settled by
this explicit pair, while H2, `k ≥ 13`, is the open remainder.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

open Erdos382

/-- Gaps `9 ≤ k ≤ 12` are realised (by the pair `(436502026483, 436502026495)`). -/
def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k ≤ 12 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Every gap `k ≥ 13` is realised. -/
def H2 : Prop :=
  ∀ k : ℕ, 13 ≤ k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 13 with hk' | hk'
  · exact h1 k hk (by omega)
  · exact h2 k hk'

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1
