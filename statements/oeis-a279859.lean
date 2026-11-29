import Mathlib

/-!
# OEIS A279859: identity and Bernoulli congruence

Source: https://oeis.org/A279859
Credit: @max-otc

Claim: (i) sum_{k>=1} (3*H(k-1)^2 + 4*H(k-1)/k)/(k^2*binomial(2k,k)) = Pi^4/360, and
(ii) for every prime p >= 7 (that is, p = prime(n), n >= 4), the p-adic rational
S_p = (p*Sum_{k=1..p-1} (...) + 3*H(p-1)/p^2)/p^2 satisfies S_p == -B_{p-5}/5 (mod p),
that is, the p-adic valuation of S_p + B_{p-5}/5 is at least 1 (this is the stated consequence
of the first congruence of part (ii), which equals a(n) == -B_{p-5}/5 mod p).
Conventions: harmonic is Mathlib's harmonic, bernoulli is Mathlib's bernoulli (B_1 = -1/2).
Not stated here: the other congruences of part (ii) (mod p^3) and the integer r itself.
-/

namespace OMA.S_oeis_a279859

/-- The summand (3*H(k-1)^2 + 4*H(k-1)/k)/(k^2*binomial(2k,k)) over ℚ. -/
def term (k : ℕ) : ℚ :=
  (3 * (harmonic (k - 1)) ^ 2 + 4 * harmonic (k - 1) / k) / ((k : ℚ) ^ 2 * (Nat.choose (2 * k) k : ℚ))

/-- The rational S_p from the OEIS name. -/
def S (p : ℕ) : ℚ :=
  ((p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), term k + 3 * harmonic (p - 1) / (p : ℚ) ^ 2) / (p : ℚ) ^ 2

theorem main :
    HasSum (fun k : ℕ => ((term (k + 1) : ℚ) : ℝ)) (Real.pi ^ 4 / 360) ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p →
      (1 : ℤ) ≤ padicValRat p (S p + bernoulli (p - 5) / 5) := by
  sorry

end OMA.S_oeis_a279859
