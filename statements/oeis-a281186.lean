import Mathlib

/-!
# OEIS A281186

Name: E.g.f. satisfies: A(x) = exp( 1/A(x) * Integral A(x)^(8/3) dx ).
Offset: 0,2
Data (first 15 terms):
1, 3, 15, 132, 1485, 22248, 389259, 8252280, 195922881, 5374450440,
161160732999, 5426241074712, 196597702744245, 7846633439714088, 333286781355259875

Comment (Paul D. Hanna, Jan 16 2017):
Conjecture: if G(x) = exp( 1/G(x) * Integral G(x)^t dx ) for some fixed real t,
then G(x) will consist entirely of nonnegative coefficients iff t >= 8/3.

Formula:
E.g.f. A(x) satisfies: A(x)^(8/3) = A'(x) * (1 + log(A(x))).
Note: the OEIS sequence is `a(n) = n! * 3^n * [x^n] G(x)` for `t = 8/3`,
whose signs match those of the coefficients of `G(x)`.
-/

namespace OMA.S_oeis_a281186

/-- Formal exponential `exp(u) = ∑ u^n / n!` of a formal power series `u` over `ℝ`. -/
noncomputable def expOf (u : PowerSeries ℝ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst u

/-- Formal real power `G ^ t = exp(t * log(G))` of a formal power series `G` with constant term `1`. -/
noncomputable def rpowOf (G : PowerSeries ℝ) (t : ℝ) : PowerSeries ℝ :=
  expOf (PowerSeries.C t * PowerSeries.logOf G)

/-- Formal antiderivative `∫₀ˣ f(u) du` of a formal power series `f`, with zero constant term. -/
noncomputable def formalIntegral (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) f / (n : ℝ)

/-- Paul D. Hanna's conjecture (OEIS A281186): if a formal power series `G(x)` over `ℝ` with
`G(0) = 1` satisfies `G(x) = exp( (1/G(x)) * ∫ G(x)^t dx )` for a fixed real `t`, then all
coefficients of `G(x)` are nonnegative if and only if `t ≥ 8/3`. -/
theorem main :
    ∀ t : ℝ, ∀ G : PowerSeries ℝ,
      PowerSeries.constantCoeff G = 1 →
      G = expOf (G⁻¹ * formalIntegral (rpowOf G t)) →
      ((∀ n : ℕ, 0 ≤ PowerSeries.coeff n G) ↔ (8 : ℝ) / 3 ≤ t) := by
  sorry

end OMA.S_oeis_a281186
