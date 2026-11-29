import Mathlib

/-!
# A122437: Allowable values of the dropping time of the Collatz (3x+1) iteration.

Source: https://oeis.org/A122437
Credit: @Aryan-Poonacha

A126241 gives Terras's conjecture for the shortcut map, where an odd step
includes the following halving. In the ordinary map each of those odd steps
takes two iterations. The intermediate value 3*m+1 exceeds m, so the first
drop occurs at a shortcut endpoint. A122437 lists the binary lengths of 6^k
for k starting at zero.
-/

namespace OMA.S_oeis_a122437

def shortcut (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else (3 * m + 1) / 2

def oddSteps (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => oddSteps n d + (shortcut^[d] n) % 2

def terrasConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ,
    IsLeast {j : ℕ | shortcut^[j] n < n} d ↔
    IsLeast {j : ℕ | 3 ^ oddSteps n j < 2 ^ j} d

theorem main : terrasConjecture →
    ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, IsLeast {j : ℕ | shortcut^[j] n < n} d →
    ∃ k : ℕ, d + oddSteps n d = Nat.log 2 (6 ^ k) + 1 := by
  sorry

end OMA.S_oeis_a122437
