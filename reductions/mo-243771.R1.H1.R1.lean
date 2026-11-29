import OMAReductions.R_mo_243771_R1
import Mathlib

/-!
# Prime factorial residues for `p ≡ 1 (mod 4)`: the index `k = 3`

Target: step `mo-243771.R1.H1`. For a prime `p > 5` with `p ≡ 1 (mod 4)` we need a prime
`q < p` and `2 ≤ k ≤ (p - 1) / 2` with `q ≡ k! (mod p)` (and `k > 2`) or
`q · k! ≡ (-1)^(k+1) (mod p)`.

The reflected condition at `k = 3` reads `6q ≡ 1 (mod p)`, whose solution in `[0, p)` is
`q = (p + 1) / 6` when `p ≡ 2 (mod 3)` and `q = (5p + 1) / 6` when `p ≡ 1 (mod 3)`
(for `p ≥ 7` we have `3 ≤ (p - 1) / 2`). The direct conditions at small `k` give no prime once
`p` exceeds `k!` (`q = k!` itself), and the reflected index `k = 2` gives the even number
`(p - 1) / 2`. So the first genuinely arithmetic candidate is the inverse of `6`.

* `H1`: that candidate is prime;
* `H2`: it is composite, and one must look at larger `k`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_243771_R1_H1_R1

/-- The inverse of `6` modulo `p` is prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 1 →
    ((p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)) →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ (p - 1) / 2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1))

/-- The inverse of `6` modulo `p` is not prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 1 →
    ¬ ((p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)) →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ (p - 1) / 2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1))

theorem main : H1 → H2 → OMA.R_mo_243771_R1.H1 := by
  intro h1 h2 p hp h5 h4
  by_cases h : (p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)
  · exact h1 p hp h5 h4 h
  · exact h2 p hp h5 h4 h

end OMA.R_mo_243771_R1_H1_R1
