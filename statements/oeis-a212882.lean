import Mathlib

/-!
# A212882: Carmichael numbers of the form k(2k-1)(pk-p+1)(2pk-2p+1)

Source: https://oeis.org/A212882
Credit: @max-otc

Claim (conjecture): for every odd p, there are infinitely many Carmichael numbers of the form
k*(2k-1)*(p*k-p+1)*(2*p*k-2*p+1).
Conventions: p ranges over odd numbers p ≥ 3, matching the sequence (p = 1 gives a perfect square, never Carmichael).
k ≥ 1, so the natural-number subtractions do not truncate.
Carmichael means: composite, squarefree, and (q-1) ∣ (n-1) for every prime q ∣ n (Korselt).
-/

namespace OMA.S_oeis_a212882

/-- Korselt characterization of Carmichael numbers: composite, squarefree, and
`q - 1 ∣ n - 1` for every prime divisor `q`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n - 1)

theorem main : ∀ p : ℕ, Odd p → 3 ≤ p →
    Set.Infinite {n : ℕ | IsCarmichael n ∧ ∃ k : ℕ, 1 ≤ k ∧
      n = k * (2 * k - 1) * (p * k - p + 1) * (2 * p * k - 2 * p + 1)} := by
  sorry

end OMA.S_oeis_a212882
