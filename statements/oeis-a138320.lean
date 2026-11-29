import Mathlib

/-!
# OEIS A138320: Numerators of F_n - H_n (squarefree totient harmonic analog minus harmonic numbers)

Source: https://oeis.org/A138320
Credit: Sudharsan Rajendiran

A138320(n) is the numerator of `F_n - H_n`, where `F_n = ∑_{k=1..n} μ(k)^2 / φ(k)` is the
squarefree totient analog of the harmonic numbers and `H_n = ∑_{k=1..n} 1/k`. Dick Boland (2008)
states that `F_n - H_n` approaches a constant `kappa`, conjectured to equal `B_3 - γ` (Mertens' third
constant minus Euler's constant). Following A138312/A138313, `B_3 - γ = ∑_p log p / (p (p - 1))` over
the primes `p`; we state `F_n - H_n → ∑_p log p / (p (p - 1))`.

Conventions: offset 1; `μ` is `ArithmeticFunction.moebius`, `φ` is `Nat.totient`; `F` and `H` are
rational; the sum over primes is a `tsum` over `Nat.Primes`.
-/

namespace OMA.S_oeis_a138320

/-- `F_n = ∑_{k=1..n} μ(k)^2 / φ(k)`. -/
def F (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℚ) ^ 2 / (Nat.totient k : ℚ)

/-- The harmonic number `H_n = ∑_{k=1..n} 1/k`. -/
def H (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℚ)

/-- A138320(n): the numerator of `F_n - H_n`. -/
def a (n : ℕ) : ℤ := (F n - H n).num

theorem main :
    Filter.Tendsto (fun n : ℕ => ((F n - H n : ℚ) : ℝ)) Filter.atTop
      (nhds (∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) := by
  sorry

end OMA.S_oeis_a138320
