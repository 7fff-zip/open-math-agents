import Mathlib

/-!
# OEIS A277410: column generating functions of a triangle defined by a functional equation

Source: https://oeis.org/A277410
Credit: Sudharsan Rajendiran

The g.f. `A(x,y)` satisfies `A(x - y G(x,y), y) = x + (1-y) G(x,y)` where `G(x,y) = ∫ A(x,y) dx`,
and `T(n,k)` is `n!` times the coefficient of `x^n y^k` in `A(x,y)` (rows `n ≥ 1`, `k = 0..n-1`).
Paul D. Hanna (Nov 2016), after an observation of Colin Barker, conjectured: if `F(k,x)` is the
o.g.f. of column `k`, then
`F(k,x) = P(k,x) x^(k+1) / Product_{j=0..k} (1 - (j+1) x)^(2(k-j)+1)` where `P(k,x)` is a
polynomial of degree `k(k+1)`, for every `k ≥ 0`. We state this with the denominator multiplied
across, as an identity of formal power series over `ℚ`.

Conventions: `A` is computed as in the entry's PARI program, by the iteration
`A ← x + G(y A + (1-y) x)` (the entry's equivalent form `A(x,y) = x + G(y A(x,y) + (1-y) x, y)`),
starting from `A = x`; after `n` steps the coefficient of `x^n` is final. Bivariate polynomials
are `Polynomial (Polynomial ℚ)` with outer variable `x` and inner variable `y`. Column `k` has
`T(n,k) = 0` for `n ≤ k` (the coefficient is then zero), so its o.g.f. is `Sum_n T(n,k) x^n`.
-/

namespace OMA.S_oeis_a277410

/-- The formal integral `∫ p dx` of a polynomial in `x` with coefficients in `ℚ[y]`. -/
noncomputable def integ (p : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  p.sum fun n c => Polynomial.monomial (n + 1) (Polynomial.C (((n : ℚ) + 1)⁻¹) * c)

/-- The iteration `A₀ = x`, `A_{i+1} = x + G_i(y A_i + (1-y) x)` with `G_i = ∫ A_i dx`. -/
noncomputable def iter : ℕ → Polynomial (Polynomial ℚ)
  | 0 => Polynomial.X
  | i + 1 => Polynomial.X + (integ (iter i)).comp
      (Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X)

/-- `T(n,k)`: `n!` times the coefficient of `x^n y^k` in `A(x,y)`. -/
noncomputable def T (n k : ℕ) : ℚ :=
  (Nat.factorial n : ℚ) * ((iter n).coeff n).coeff k

open PowerSeries in
theorem main :
    ∀ k : ℕ, ∃ P : Polynomial ℚ, P.natDegree = k * (k + 1) ∧
      PowerSeries.mk (fun n => T n k) *
          ∏ j ∈ Finset.range (k + 1), (1 - ((j : ℚ) + 1) • X) ^ (2 * (k - j) + 1) =
        (P : PowerSeries ℚ) * X ^ (k + 1) := by
  sorry

end OMA.S_oeis_a277410
