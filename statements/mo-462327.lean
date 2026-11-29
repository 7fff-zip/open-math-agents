import Mathlib

/-!
# Ramanujan's continued fraction for the Hurwitz zeta value ζ(3, x+1)

Source: https://mathoverflow.net/questions/462327

Credit: @max-otc

Claim (Ramanujan, Entry 32iii): with v = 2x(x+1), the continued fraction
1/(v+1 - 1^6/(3(v+3) - 2^6/(5(v+7) - 3^6/(7(v+13) - ...)))) converges to
ζ(3, x+1) = ∑_{k≥1} 1/(x+k)^3.
Conventions: the partial denominators are b_n = (2n+1)(v + n^2+n+1) for n ≥ 0, and the partial numerators are n^6 for n ≥ 1.
The value is the limit of the convergents, and the convergent of depth m is 1 / T v 0 m.
The range of x is not stated in the source; here x is a real number with 0 ≤ x (this covers the cases x = 0 and x = 1 mentioned).
Not stated here: the second rephrased form (it is the same fraction), and complex x.
-/

namespace OMA.S_mo_462327

/-- Partial denominator `b_n = (2n+1)(v + n^2 + n + 1)`. -/
def b (v : ℝ) (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * (v + (n : ℝ) ^ 2 + n + 1)

/-- Tail of the continued fraction starting at index `n`, truncated at depth `m`:
`T v n 0 = b n`, `T v n (m+1) = b n - (n+1)^6 / T v (n+1) m`. -/
noncomputable def T (v : ℝ) : ℕ → ℕ → ℝ
  | n, 0 => b v n
  | n, m + 1 => b v n - ((n : ℝ) + 1) ^ 6 / T v (n + 1) m

theorem main : ∀ x : ℝ, 0 ≤ x →
    Filter.Tendsto (fun m : ℕ => 1 / T (2 * x * (x + 1)) 0 m) Filter.atTop
      (nhds (∑' k : ℕ, 1 / (x + ((k : ℝ) + 1)) ^ 3)) := by
  sorry

end OMA.S_mo_462327
