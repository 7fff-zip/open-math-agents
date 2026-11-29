import Mathlib

/-!
# Peter Bala's supercongruence conjecture for A267219

Source: https://oeis.org/A267219

Credit: @max-otc

Claim: let A(x) = exp(sum_{n>=1} A002895(n) x^n / n), where A002895 is the Domb numbers. For an integer m, put u_m(N) = [x^N] A(x)^(m*N/4). Then u_m(n*p^r) == u_m(n*p^(r-1)) (mod p^(2r)) for all primes p >= 5 and all n, r >= 1.

Conventions: A is characterised by A(0)=1 and N*a(N) = sum_{k<N} d(N-k)*a(k). B = A^(1/4) is the unique series over Q with constant term 1 and B^4 = A. Then A^(m*N/4) = B^(m*N), with B inverse used for negative m. The congruence means the difference of the two rationals equals p^(2r) times an integer.

Not stated here: the remark that A^(1/4) appears to have integer coefficients, and the asymptotic formula for a(n).
-/

namespace OMA.S_oeis_a267219

/-- Domb numbers A002895, as rationals. -/
def domb (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) ^ 2) * ((2 * k).choose k : ℚ) * ((2 * (n - k)).choose (n - k) : ℚ)

/-- Coefficient N of B^(m*N) for integer m, using the inverse series when m is negative. -/
noncomputable def u (B : PowerSeries ℚ) (m : ℤ) (N : ℕ) : ℚ :=
  PowerSeries.coeff N (if 0 ≤ m then B ^ (m.toNat * N) else (B⁻¹) ^ ((-m).toNat * N))

theorem main :
    ∀ A B : PowerSeries ℚ,
      PowerSeries.constantCoeff A = 1 →
      (∀ N : ℕ, (N : ℚ) * PowerSeries.coeff N A =
          ∑ k ∈ Finset.range N, domb (N - k) * PowerSeries.coeff k A) →
      PowerSeries.constantCoeff B = 1 →
      B ^ 4 = A →
      ∀ m : ℤ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 0 < n → 0 < r →
        ∃ k : ℤ, u B m (n * p ^ r) - u B m (n * p ^ (r - 1)) = ((p : ℚ) ^ (2 * r)) * (k : ℚ) := by
  sorry

end OMA.S_oeis_a267219
