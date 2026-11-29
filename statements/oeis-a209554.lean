import Mathlib

/-!
# Shevelev's conjecture on the property S_k (A209554 comments)

Source: https://oeis.org/A209554
Credit: @max-otc

Claim: for every k ≥ 2 and every odd n > 3, n has property S_k iff n = 2^(2k-1)*t + 1 for some t.
Property S_k: for every m in [0,n) with Hamming distance D(m,n) in [2,k], there is h in (m,n)
with D(m,h) = D(m,n).
Conventions: D(a,b) is the number of 1s in the binary expansion of a XOR b. The integer t is a natural number.
Not stated here: the coincidence of A209544 and A209554 with A007519 and A133870 (it depends on A206853's operation).
-/

namespace OMA.S_oeis_a209554

/-- Hamming distance of the binary expansions of `a` and `b`. -/
def hamming (a b : ℕ) : ℕ := (Nat.digits 2 (a ^^^ b)).sum

/-- Property S_k of `n`. -/
def S (k n : ℕ) : Prop :=
  ∀ m, m < n → 2 ≤ hamming m n → hamming m n ≤ k →
    ∃ h, m < h ∧ h < n ∧ hamming m h = hamming m n

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, Odd n → 3 < n →
    (S k n ↔ ∃ t : ℕ, n = 2 ^ (2 * k - 1) * t + 1) := by
  sorry

end OMA.S_oeis_a209554
