import Mathlib

/-!
# Hankel determinants of Domb numbers modulo `p²`

Source: https://mathoverflow.net/questions/368072
Credit: @petepp2

The Domb numbers are `D_n = ∑_{k=0}^{n} C(n,k)² C(2k,k) C(2(n-k), n-k)` (OEIS A002895). The
source lists three conjectural congruences of Z.-W. Sun. Conjecture 3 (2013; Conjecture 79 of Sun's
"Open conjectures on congruences", see also OEIS A228289): for every prime `p > 3`,
`det[D_{i+j}]_{0 ≤ i,j ≤ p-1} ≡ (-1/p)(4x² - 2p) (mod p²)` if `p = x² + 3y²` with `x, y ∈ ℤ`, and
`≡ 0 (mod p²)` if `p ≡ 2 (mod 3)`.

We state Conjecture 3 (the answer to the question reports progress only on Conjecture 1). The
Legendre symbol `(-1/p)` is written as the Jacobi symbol `jacobiSym (-1) p`, which agrees with it
for primes `p`.
-/

namespace OMA.S_mo_368072

/-- The Domb numbers. -/
def domb (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ))

/-- The Hankel determinant `det[D_{i+j}]_{0 ≤ i,j ≤ p-1}`. -/
def hankelDet (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin p => domb ((i : ℕ) + (j : ℕ))).det

/-- MathOverflow 368072, Conjecture 3 (Z.-W. Sun). -/
theorem main : ∀ p : ℕ, p.Prime → 3 < p →
    (∀ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
      hankelDet p ≡ jacobiSym (-1) p * (4 * x ^ 2 - 2 * p) [ZMOD (p : ℤ) ^ 2]) ∧
    (p % 3 = 2 → hankelDet p ≡ 0 [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_mo_368072
