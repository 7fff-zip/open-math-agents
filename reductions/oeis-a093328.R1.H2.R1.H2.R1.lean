import OMAReductions.R_oeis_a093328_R1_H2_R1
import Mathlib

/-!
# `2n² + 3 = k^p`: a local obstruction at the safe prime `q = 2p + 1`

Target: step `oeis-a093328.R1.H2.R1.H2` (prime exponents `p ≡ ±1 (mod 8)`, `p ≥ 5`, base
`k ≡ 3 (mod 8)`).

Let `q = 2p + 1` be prime. Every `p`-th power is `0` or `±1` modulo `q` (Fermat: `(k^p)² = k^(q-1)`).
So `2n² + 3 = k^p` forces, modulo `q`, one of `(2n)² = -6`, `n² = -1` or `n² = -2`.
When `p ≡ 11 (mod 12)` we have `q ≡ 23 (mod 24)`: then `-1` and `-2` are non-residues
(`q ≡ 3 (mod 4)`, `q ≡ 7 (mod 8)`), and so is `-6`, since `(3 | q) = -(q | 3) = -(2 | 3) = 1` by
quadratic reciprocity. Examples: `p = 11, 23, 83, 131, 179, 191, 239`.

* `H1`: `p ≡ 11 (mod 12)` and `2p + 1` is prime (no solutions, by the obstruction above);
* `H2`: the other exponents `p ≡ ±1 (mod 8)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a093328_R1_H2_R1_H2_R1

/-- Exponents `p ≡ 11 (mod 12)` with `2p + 1` prime. -/
def H1 : Prop := ∀ n k p : ℕ, p.Prime → 5 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) → k % 8 = 3 →
  p % 12 = 11 → (2 * p + 1).Prime →
  k ^ p ≠ 2 * n ^ 2 + 3

/-- The other prime exponents `p ≥ 5`. -/
def H2 : Prop := ∀ n k p : ℕ, p.Prime → 5 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) → k % 8 = 3 →
  ¬ (p % 12 = 11 ∧ (2 * p + 1).Prime) →
  k ^ p ≠ 2 * n ^ 2 + 3

theorem main : H1 → H2 → OMA.R_oeis_a093328_R1_H2_R1.H2 := by
  intro h1 h2 n k p hp h5 h8 hk
  by_cases h : p % 12 = 11 ∧ (2 * p + 1).Prime
  · exact h1 n k p hp h5 h8 hk h.1 h.2
  · exact h2 n k p hp h5 h8 hk h

end OMA.R_oeis_a093328_R1_H2_R1_H2_R1
