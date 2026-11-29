import Mathlib

/-!
# Zeros of Bernoulli polynomials inside the unit circle (OEIS A284849)

Source: https://oeis.org/A284849
Credit: @jarrettbranch

`a(n)` is the number of zeros strictly inside the unit circle of the Bernoulli polynomial `B(n,x)`.
The comments: *Conjecture: for n > 63, a(n) = 3 for n == 1 (mod 4) and a(n) = 4 otherwise.*

Conventions:
* `B(n,x)` is `Polynomial.bernoulli n` over `ℚ`, mapped to `ℂ`; zeros are counted with multiplicity
  (Bernoulli polynomials have simple zeros, so this is the number of distinct zeros).
-/

namespace OMA.S_oeis_a284849

open Polynomial

/-- The number of zeros of `B(n,x)` in the open unit disc. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 1).card

/-- The conjecture of A284849. -/
theorem main : ∀ n : ℕ, 63 < n → a n = if n % 4 = 1 then 3 else 4 := by
  sorry

end OMA.S_oeis_a284849
