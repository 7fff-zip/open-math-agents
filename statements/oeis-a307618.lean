import Mathlib

/-!
# OEIS A307618: a(n) = C(4n,2n) C(2n,n)^3

Source: https://oeis.org/A307618
Credit: Sudharsan Rajendiran

A307618(n) = `C(4n,2n) C(2n,n)^3` (offset 0) satisfies the supercongruences
`a(n p^j) = a(n p^(j-1)) (mod p^(3j))` for all primes `p >= 5` and positive integers `n`, `j`.
Peter Bala (Oct 19 2025) notes that `a(n) = [x^n] F(x)^(48n)` for a power series
`F(x) = 1 + x + 110x^2 + 32219x^3 + ...` which appears to have integer coefficients, and conjectures
that for each integer `k` the sequence `f_k(n) = [x^n] F(x)^(kn)` satisfies the same
supercongruences. He also notes that `E(x) = exp((1/48) Sum_{n>=1} a(n) x^n/n)` appears to have
integer coefficients, and conjectures that for each integer `k` the sequence
`e_k(n) = [x^n] E(x)^(kn)` satisfies the same supercongruences. We state all four claims as a
conjunction.

Conventions: `F` is any power series over `ℚ` with constant term `1` and `[x^n] F^(48n) = a(n)`
for all `n`; it is unique, since `[x^n] F^(48n)` equals `48 n f_n` plus a polynomial in
`f_1, ..., f_(n-1)`. `E` is `PowerSeries.subst L (PowerSeries.exp ℚ)` with
`L = Sum_{n>=1} a(n) x^n/(48 n)`. For an integer `k`, `G^k` means `G^k` if `k ≥ 0` and
`(G⁻¹)^(-k)` otherwise (`G` has constant term `1`, so is invertible). Integrality is
`∃ z : ℤ, coefficient = z`; a congruence modulo `p^(3j)` is the difference being `p^(3j)` times an
integer.
-/

namespace OMA.S_oeis_a307618

/-- A307618(n) = C(4n,2n) C(2n,n)^3. -/
def a (n : ℕ) : ℕ := (4 * n).choose (2 * n) * (2 * n).choose n ^ 3

/-- `[x^n] G^(k n)` for an integer `k` (negative powers via the inverse series). -/
noncomputable def powCoeff (G : PowerSeries ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  if 0 ≤ k then PowerSeries.coeff n (G ^ (k.toNat * n))
  else PowerSeries.coeff n (G⁻¹ ^ ((-k).toNat * n))

/-- `E(x) = exp((1/48) Sum_{n>=1} a(n) x^n/n)`. -/
noncomputable def E : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) / (48 * n))
    (PowerSeries.exp ℚ)

/-- The supercongruences `u(n p^j) = u(n p^(j-1)) (mod p^(3j))` for primes `p >= 5`. -/
def SuperCong (u : ℕ → ℚ) : Prop :=
  ∀ p n j : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ j →
    ∃ z : ℤ, u (n * p ^ j) - u (n * p ^ (j - 1)) = ((p : ℚ) ^ (3 * j)) * (z : ℚ)

theorem main :
    ∀ F : PowerSeries ℚ, PowerSeries.constantCoeff F = 1 →
      (∀ n : ℕ, PowerSeries.coeff n (F ^ (48 * n)) = (a n : ℚ)) →
    (∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n F = (z : ℚ)) ∧
      (∀ k : ℤ, SuperCong (powCoeff F k)) ∧
      (∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n E = (z : ℚ)) ∧
      (∀ k : ℤ, SuperCong (powCoeff E k)) := by
  sorry

end OMA.S_oeis_a307618
