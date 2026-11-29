import Mathlib

/-!
# OEIS A192718: Elements of A192628 congruent to 7 (mod 8)

Source: https://oeis.org/A192718
Credit: Sudharsan Rajendiran

Let `Sigma(q) = Σ_{k ≥ 0} sigma(k) q^k` reduced modulo 2, with the convention `sigma(0) = 1`.
A192628 lists the exponents of the nonvanishing monomials of the reciprocal `1/Sigma(q)` (over
GF(2)), and A192718 lists those elements of A192628 that are congruent to 7 (mod 8). The entry
conjectures that this congruence class has (nonzero) asymptotic density `1/32`. We state that
the natural density of A192718 is `1/32`.

Conventions: the series lives in `PowerSeries (ZMod 2)`; the reciprocal is described as the
(unique) power series `g` with `Sigma * g = 1`. The density is the limit of
`#{k ≤ x : k in A192718} / x` as `x → ∞`.
-/

namespace OMA.S_oeis_a192718

/-- The binary generating function of `sigma`, with `sigma(0) := 1`. -/
noncomputable def Sigma : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if k = 0 then 1 else ((ArithmeticFunction.sigma 1 k : ℕ) : ZMod 2)

theorem main :
    ∀ g : PowerSeries (ZMod 2), Sigma * g = 1 →
      Filter.Tendsto
        (fun x : ℕ => (Set.ncard {k : ℕ | k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7} : ℝ) / x)
        Filter.atTop (nhds (1 / 32)) := by
  sorry

end OMA.S_oeis_a192718
