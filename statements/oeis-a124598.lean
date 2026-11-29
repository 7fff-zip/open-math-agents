import Mathlib

/-!
# A124598: Primes p of the form k^2+s where k > 1 and 1 <= s < (k+1)^2, such that q = k^4+s is prime and larger than p.

Source: https://oeis.org/A124598
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a124598

/-- Membership in A124598, using the bounds in the name of the entry. -/
def isTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k s : ℕ, 1 < k ∧ 1 ≤ s ∧ s < (k + 1) ^ 2 ∧
    p = k ^ 2 + s ∧ (k ^ 4 + s).Prime ∧ p < k ^ 4 + s

-- A126769 identifies the special case: one base exceeds 1 and the rest are 1.
-- There are at least two squares, and raising their bases to the fourth power
-- gives a larger prime.
theorem main : ∀ p, isTerm p → ∃ k s : ℕ, 1 < k ∧ 0 < s ∧
    let bases := k :: List.replicate s 1
    (bases.map (fun x => x ^ 2)).sum = p ∧
    (bases.map (fun x => x ^ 4)).sum.Prime ∧ p < (bases.map (fun x => x ^ 4)).sum := by
  sorry

end OMA.S_oeis_a124598
