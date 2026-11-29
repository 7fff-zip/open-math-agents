import Mathlib

/-!
# A153010: Indices of A153007 where the entry equals zero.

Source: https://oeis.org/A153010

The sequence lists, in increasing order, the indices `n ≥ 0` with `A153007(n) = 0`, where
`A153007(n) = A000217(n) - A153006(n)` is the triangular number `n(n+1)/2` minus the toothpick
number `A153006(n)` (toothpick sequence starting at the outside corner of an infinite square
from which protrudes a half toothpick). Data: 0, 1, 2, 3, 7, 15, 31, 63, 127, 255, ...

Conjectures (Colin Barker, Nov 24 2019, from the formula section of the entry):
G.f.: x*(1 - x - x^2 + 2*x^3) / ((1 - x)*(1 - 2*x)).
a(n) = 3*a(n-1) - 2*a(n-2) for n>4.
a(n) = 2^(n-1) - 1 for n>2.

Formalization notes.
* Offset 0: `a 0 = 0` is the least index with `A153007 = 0`, and `a n = Nat.nth Z n` where `Z`
  is the set of indices `m` with `A153007(m) = 0`.
* A153006 is encoded by the generating function given in its entry (N. J. A. Sloane,
  May 20 2009): `x*((1 + x)/(1 - x)) * Product_{n >= 1} (1 + x^(2^n-1) + 2*x^(2^n))`, taken in
  `ℚ⟦X⟧`. Factor `k` of the product is `1` modulo `x^(2^k - 1)`, so the coefficient of `x^n`
  only depends on the factors with `2^k - 1 ≤ n`, all of which have `k ≤ n`; we therefore take
  the coefficient of `x^n` in the partial product over `1 ≤ k ≤ n`.
* `A153007(n)` is computed in `ℚ`. The g.f. claim is stated by multiplying out the
  denominator; the recurrence is stated in `ℤ` and the closed form in `ℕ`
  (`2^(n-1) ≥ 1`, so the subtraction is exact).
-/

namespace OMA.S_oeis_a153010

open PowerSeries

/-- The g.f. of A153006 with the product truncated to the factors `1 ≤ k ≤ K`. -/
noncomputable def toothpickGF (K : ℕ) : PowerSeries ℚ :=
  X * (1 + X) * (1 - X)⁻¹ * ∏ k ∈ Finset.Icc 1 K, (1 + X ^ (2 ^ k - 1) + 2 * X ^ (2 ^ k))

/-- A153006(n), the toothpick sequence starting at the outside corner of an infinite square. -/
noncomputable def A153006 (n : ℕ) : ℚ := coeff n (toothpickGF n)

/-- A153007(n) = A000217(n) - A153006(n). -/
noncomputable def A153007 (n : ℕ) : ℚ := (n : ℚ) * (n + 1) / 2 - A153006 n

/-- A153010(n): the `n`-th index (from `0`) where A153007 vanishes. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => A153007 m = 0) n

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X)) =
      X * (1 - X - X ^ 2 + 2 * X ^ 3)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 2 * (a (n - 2) : ℤ)) ∧
    (∀ n : ℕ, 2 < n → a n = 2 ^ (n - 1) - 1) := by
  sorry

end OMA.S_oeis_a153010
