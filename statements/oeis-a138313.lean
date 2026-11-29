import Mathlib

/-!
# OEIS A138313: Decimal expansion of kappa = lim (F_n - H_n)

Source: https://oeis.org/A138313
Credit: Sudharsan Rajendiran

A138313 is the decimal expansion of `κ = lim_{n → ∞} (F_n - H_n) = 0.755366...`, where
`H_n = ∑_{k=1}^{n} 1/k` is the `n`-th harmonic number and `F_n = ∑_{k=1}^{n} μ(k)^2/φ(k)` is the
squarefree totient analog of `H_n`. The entry conjectures that `κ` equals Mertens's constant `B_3`
minus Euler's constant (A138312), where `B_3 - γ` is given by `∑_{i ≥ 1} log p_i/(p_i (p_i - 1))`
over the primes `p_i`. We state this: `F_n - H_n` converges to `∑_p log p/(p (p - 1))`.

Conventions: `μ(k)^2` is the indicator of `k` being squarefree (`Squarefree k`); `φ` is
`Nat.totient`; the series over primes is the (absolutely convergent) `tsum` over `Nat.Primes`.
-/

namespace OMA.S_oeis_a138313

/-- `F_n = ∑_{k=1}^{n} μ(k)^2/φ(k)`, the squarefree totient analog of the harmonic numbers. -/
noncomputable def F (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, if Squarefree k then 1 / (Nat.totient k : ℝ) else 0

/-- `H_n = ∑_{k=1}^{n} 1/k`, the `n`-th harmonic number. -/
noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)

/-- `B_3 - γ = ∑_p log p/(p (p - 1))`, summed over all primes `p`. -/
noncomputable def B3MinusGamma : ℝ :=
  ∑' p : Nat.Primes, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))

theorem main :
    Filter.Tendsto (fun n : ℕ => F n - H n) Filter.atTop (nhds B3MinusGamma) := by
  sorry

end OMA.S_oeis_a138313
