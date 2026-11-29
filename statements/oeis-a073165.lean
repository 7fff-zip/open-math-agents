import Mathlib

/-!
# A073165: g.f. of row n of the array T(n+k,k) as a hypergeometric series

Source: https://oeis.org/A073165

Credit: @max-otc

Claim (Paul Barry's conjecture): the row n of the array T(n+k,k) has g.f. with m = floor(n/2),
(m+1)F(m)(1, 3/2, 5/2, ..., (2m+1)/2 ; n, n-1, ..., n-m+1 ; 2^n x).
Conventions: T(n+k,k) is taken from Ralf Stephan's product formula
prod_{1<=i<=j<=k} (n+i+j-1)/(i+j-1), computed in ℚ. The claim is stated as equality of the
coefficient of x^k for all n, k ≥ 0, with Pochhammer symbols (a)_k as ascPochhammer evaluations.
Upper parameters: a_0 = 1, a_i = (2i+1)/2 for 1 ≤ i ≤ m. Lower parameters: n - j, 0 ≤ j < m.
-/

namespace OMA.S_oeis_a073165

/-- T(n+k,k) via the product formula over 1 ≤ i ≤ j ≤ k. -/
def rowT (n k : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
    ((n : ℚ) + i + j - 1) / ((i : ℚ) + j - 1)

/-- Upper parameter a_i: 1 for i = 0, and (2i+1)/2 otherwise. -/
def upper (i : ℕ) : ℚ := if i = 0 then 1 else (2 * (i : ℚ) + 1) / 2

/-- Coefficient of x^k in the hypergeometric series with m = n/2. -/
noncomputable def hyperCoeff (n k : ℕ) : ℚ :=
  ((∏ i ∈ Finset.range (n / 2 + 1), (ascPochhammer ℚ k).eval (upper i)) /
    (∏ j ∈ Finset.range (n / 2), (ascPochhammer ℚ k).eval ((n : ℚ) - j))) *
    ((2 : ℚ) ^ n) ^ k / (k.factorial : ℚ)

theorem main : ∀ n k : ℕ, rowT n k = hyperCoeff n k := by
  sorry

end OMA.S_oeis_a073165
