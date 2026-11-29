import OMAReductions.R_oeis_a237588_R1
import Mathlib
/-!
# A237588, step `oeis-a237588.R1.H2`: even `n` whose odd part is a prime power
The step asks that `σ(n) ≠ 2n - 1` for even `n` that is not a power of `2`. When the odd part of
`n` is a prime power, `n = 2^k p^j`, the equation `(2^{k+1} - 1) σ(p^j) = 2^{k+1} p^j - 1` together
with `(p - 1) σ(p^j) = p^{j+1} - 1` forces `(2^{k+1} - p)(p^j - 1) = 0`, impossible for odd `p`
and `j ≥ 1`.
* `H1`: `n = 2^k p^j` for a prime `p`;
* `H2`: the odd part of `n` has at least two distinct prime factors (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a237588_R1_H2_R1

/-- The odd part of `n` is a prime power. -/
def H1 : Prop := ∀ n : ℕ, Even n → 1 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) →
  (∃ k p j : ℕ, p.Prime ∧ n = 2 ^ k * p ^ j) → OMA.S_oeis_a237588.a n ≠ 0

/-- The odd part of `n` is not a prime power. -/
def H2 : Prop := ∀ n : ℕ, Even n → 1 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) →
  (¬ ∃ k p j : ℕ, p.Prime ∧ n = 2 ^ k * p ^ j) → OMA.S_oeis_a237588.a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1.H2 := by
  intro h1 h2 n hn hn1 hk
  by_cases h : ∃ k p j : ℕ, p.Prime ∧ n = 2 ^ k * p ^ j
  · exact h1 n hn hn1 hk h
  · exact h2 n hn hn1 hk h

end OMA.R_oeis_a237588_R1_H2_R1
