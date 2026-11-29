import Mathlib

/-!
# A uniform endpoint estimate for a truncated binomial power sum

The upper and lower bounds isolate the signed endpoint terms. The explicit remainder uses the smaller of the total binomial mass and a polynomial in the exponent. Both indices can vary independently.

Source: https://mathoverflow.net/questions/93973
Credit: @marcusbuffett
-/

namespace OMA.S_mo_93973

open Finset

def powerSum (n p : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), ((n : ℤ) - 2*i)^p * (p.choose i : ℤ)

theorem main : ∀ p : ℕ, 2 ≤ p →
    powerSum 0 p = 0 ∧ ∀ n : ℕ,
      |powerSum (n+1) p - (((n+1 : ℕ) : ℤ)^p +
        (-((n+1 : ℕ) : ℤ))^p * (p.choose (n+1) : ℤ))| ≤
      (((n-1 : ℕ) : ℤ)^p) * (min (2^p) (n*p^n) : ℕ) := by sorry

end OMA.S_mo_93973
