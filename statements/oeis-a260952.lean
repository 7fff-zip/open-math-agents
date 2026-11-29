import Mathlib

/-!
# OEIS A260952: coefficients in the asymptotic expansion of A109253 and A112225

Source: https://oeis.org/A260952
Credit: Sudharsan Rajendiran

A109253 has o.g.f. `g(2x)/g(x)` with `g(x) = Sum_{n>=0} n! x^n`, and (Vaclav Kotesovec, 2015)
`A109253(n) / (n! 2^n) ~ Sum_{k>=0} a(k)/(2n)^k = 1 - 1/(2n) - 1/(4n^2) - 5/(8n^3) - ...`;
A260952 lists the coefficients `a(k)` (offset 0); the same coefficients appear for A112225.
Kotesovec conjectured `a(k) ~ -k! * 2^(k+1) / (9 (log 3)^(k+1))`.

Formalization conventions: we define the coefficients through A109253 (the expansion of A112225 has
the same coefficients, as stated in the entry). A109253 is defined from its g.f. as a power series
over `ℚ`. The coefficients are characterized as those of the asymptotic expansion: for every `K`,
`A109253(n)/(n! 2^n) - Sum_{k<K} a(k)/(2n)^k = O(1/n^K)` as `n → ∞` (such coefficients are unique).
We state: any real sequence `c` with this property satisfies the conjectured asymptotic.
-/

namespace OMA.S_oeis_a260952

/-- A109253(n): the coefficient of `x^n` in `g(2x)/g(x)`, `g(x) = Sum_{n>=0} n! x^n`. -/
noncomputable def A109253 (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((PowerSeries.mk fun k => (2 ^ k * k.factorial : ℚ)) *
    (PowerSeries.mk fun k => (k.factorial : ℚ))⁻¹)

/-- `c` is the coefficient sequence of the asymptotic expansion
`A109253(n)/(n! 2^n) ~ Sum_{k>=0} c(k)/(2n)^k`. -/
def IsExpansion (c : ℕ → ℝ) : Prop :=
  ∀ K : ℕ,
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (A109253 n : ℝ) / ((n.factorial : ℝ) * 2 ^ n) -
        ∑ k ∈ Finset.range K, c k / (2 * (n : ℝ)) ^ k)
      (fun n : ℕ => 1 / (n : ℝ) ^ K)

theorem main :
    ∀ c : ℕ → ℝ, IsExpansion c →
      Asymptotics.IsEquivalent Filter.atTop c
        (fun k : ℕ => -((k.factorial : ℝ) * 2 ^ (k + 1)) / (9 * Real.log 3 ^ (k + 1))) := by
  sorry

end OMA.S_oeis_a260952
