import Mathlib

/-!
# OEIS A246512: monotonicity conjecture for ratios

Source: https://oeis.org/A246512
Credit: @max-otc

Claim: a(n+1)/a(n) (n ≥ 1) is strictly increasing with limit 17+12√2, and
a(n+1)^(1/(n+1)) / a(n)^(1/n) (n ≥ 1) is strictly decreasing with limit 1.
Conventions: offset 1; a(n) = (∑_{k<n} (3k²+3k+1) C(n-1,k)² C(n+k,k)²) / n³ with natural
division (exact for n ≥ 1, as proved by the author cited in the OEIS entry).
Real powers are used for the n-th roots; the sequences are indexed by m with n = m+1 ≥ 1.
-/

namespace OMA.S_oeis_a246512

/-- A246512: a(n) = (∑_{k=0}^{n-1} (3k²+3k+1) C(n-1,k)² C(n+k,k)²) / n³. -/
def a (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range n, (3 * k ^ 2 + 3 * k + 1) * ((n - 1).choose k) ^ 2 * ((n + k).choose k) ^ 2) / n ^ 3

/-- The ratio a(n+1)/a(n) as a real number. -/
noncomputable def r (n : ℕ) : ℝ := (a (n + 1) : ℝ) / (a n : ℝ)

/-- The ratio a(n+1)^(1/(n+1)) / a(n)^(1/n) as a real number. -/
noncomputable def s (n : ℕ) : ℝ :=
  ((a (n + 1) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) / ((a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))

theorem main :
    StrictMono (fun m : ℕ => r (m + 1)) ∧
    Filter.Tendsto (fun m : ℕ => r (m + 1)) Filter.atTop (nhds (17 + 12 * Real.sqrt 2)) ∧
    StrictAnti (fun m : ℕ => s (m + 1)) ∧
    Filter.Tendsto (fun m : ℕ => s (m + 1)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a246512
