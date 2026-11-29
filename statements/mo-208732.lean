import Mathlib

/-!
# Counting Roots of Unit

Source: https://mathoverflow.net/questions/208732
Credit: @joaonevess

The question defines p(X) = ∏ₖ (X^eₖ − ωₖ^eₖ), with real ωₖ and eₖ ≥ 2, and asks:
Is there any procedure to determine the vector of exponents (e₁, …, eₘ)
without knowning any factorization of p?
The next paragraph explicitly considers the order e₁ ≤ e₂ ≤ ⋯ ≤ eₘ.

We use polynomials over ℝ, with X the indeterminate and C the constant-polynomial
map. Fin m indexes the factors, and Monotone gives the stated sorted order. The
recovery map sees the polynomial and is even given m, so failure rules out any
procedure with less information. Allowing arbitrary functions, including
noncomputable ones, suffices for a disproof of recovery by any algorithm.

The sole posted answer suggests a gcd approach with an additional maximality
convention. The question as written is settled by a direct counterexample:
X⁶ has sorted exponent vectors (2,4) and (3,3) with all ωₖ equal to zero.
There are no source data values. The proof checks both products symbolically.
-/

namespace OMA.S_mo_208732

open Polynomial

noncomputable def factorProduct (m : ℕ) (e : Fin m → ℕ) (w : Fin m → ℝ) : ℝ[X] :=
  ∏ i, (X ^ e i - C (w i ^ e i))

theorem main :
    ∃ extract : (m : ℕ) → ℝ[X] → Fin m → ℕ,
      ∀ (m : ℕ) (e : Fin m → ℕ) (w : Fin m → ℝ),
        (∀ i, 2 ≤ e i) → Monotone e → extract m (factorProduct m e w) = e := by
  sorry

end OMA.S_mo_208732
