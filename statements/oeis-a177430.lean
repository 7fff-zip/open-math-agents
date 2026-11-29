import Mathlib

/-!
# A177430: Least monotonically increasing logarithmic derivative consisting of only squares.

Source: https://oeis.org/A177430
Credit: @sobrien032

Paul D. Hanna, 2010. The offset is 1 (%O 1,2). Start with a(1) = 1. In degree n ≥ 2
take the least square r² with r greater than the previous root for which the coefficient
of xⁿ in exp(∑_{i=1}^{n-1} a(i)xⁱ/i + r²xⁿ/n) is integral. The entry's PARI code
searches roots through 9a(n−1), inclusive, and retains the preceding square if the search
is empty. The definitions implement this rule with exact rational coefficients. Index 0
of the root list is a placeholder and does not enter any derivative.

For F(x) = ∑_{n≥0} b(n)xⁿ with b(0) = 1, the logarithmic derivative sequence is the
positive-degree coefficients of xF′(x)/F(x). This normalization is the one in the
entry's exponential example. We use the coefficient identity of xF′(x) = D(x)F(x),
where D has constant term zero. The witness b has integer coefficients, with offset 0.

"Conjecture: the sequence {a(n)^(m/2), n>=1} forms a logarithmic derivative of an integer sequence only when m is a nonnegative even integer."

The entry leaves the exponent domain implicit. We read the power of a positive square
as a real power, so the conclusion includes integrality of m. The example also states
that the root sequence A177431 does not form such a logarithmic derivative, the m = 1 case.
-/

namespace OMA.S_oeis_a177430

/-- The root and exponential-coefficient prefixes through degree n. -/
def seriesPrefix : ℕ → List ℕ × List ℚ
  | 0 => ([0], [1])
  | 1 => ([0, 1], [1, 1])
  | n + 2 =>
    let (roots, coeffs) := seriesPrefix (n + 1)
    let prev := roots[n + 1]?.getD 0
    let tail : ℚ := (List.range (n + 1)).foldl
      (fun acc i => acc + (↑(roots[i + 1]?.getD (0 : ℕ)) : ℚ)^2 * coeffs[n + 1 - i]?.getD 0) 0
    let nextCoeff (r : ℕ) := ((r : ℚ)^2 + tail) / ((n : ℚ) + 2)
    let candidates := List.range' (prev + 1) (9 * prev^2 - prev)
    let root := (candidates.find? fun r => (nextCoeff r).den == 1).getD prev
    (roots ++ [root], coeffs ++ [nextCoeff root])

/-- The positive square root of A177430(n), for n ≥ 1. -/
def root (n : ℕ) : ℕ := (seriesPrefix n).1[n]?.getD 0

/-- The least increasing square logarithmic derivative A177430, for n ≥ 1. -/
def a (n : ℕ) : ℕ := (root n)^2

/-- Coefficient equations for xF′ = DF, with F an integral series of constant term 1. -/
def IsLogDerivative (d : ℕ → ℝ) : Prop :=
  ∃ b : ℕ → ℤ, b 0 = 1 ∧ ∀ n : ℕ,
    ((n : ℝ) + 1) * (b (n + 1) : ℝ) =
      ∑ i ∈ Finset.range (n + 1), d (i + 1) * (b (n - i) : ℝ)

/-- The specified logarithmic derivative can occur only at a nonnegative even exponent m. -/
theorem main : ∀ m : ℝ,
    IsLogDerivative (fun n => (a n : ℝ) ^ (m / 2)) → ∃ k : ℕ, m = 2 * (k : ℝ) := by
  sorry

end OMA.S_oeis_a177430
