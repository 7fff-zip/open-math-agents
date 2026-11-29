import FormalConjectures.Wikipedia.CramerConjecture

/-!
# Strong numerical Cramér inequality: split off the first indices

H1 is the inequality `p_{n+1} - p_n < (log p_n)^2` for the indices `4 ≤ n < 50` (primes up to
229). Each case is a finite check: with `k` such that `16 * g_n ≤ k^2` it suffices that
`e^k < p_n^4`, i.e. `log p_n > k / 4`. H2 is the inequality for `n ≥ 50`.
-/

-- Credit: @dogaozden

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1

/-- The indices `4 ≤ n < 50`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n < 50 → CramerConjecture.cramerRatio n < 1

/-- The open part: indices from 50 on. -/
def H2 : Prop := ∀ n : ℕ, 50 ≤ n → CramerConjecture.cramerRatio n < 1

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture.variants.strict_bound := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 50 with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1
