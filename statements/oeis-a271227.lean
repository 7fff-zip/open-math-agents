import Mathlib

/-!
# OEIS A271227: number of solutions to y^2 = x^3 + 17 (mod p)

Source: https://oeis.org/A271227
Credit: Sudharsan Rajendiran

A271227(n) (offset 1) is the number of solutions `(x, y)` modulo `p = prime(n)` of the congruence
`y^2 ≡ x^3 + 17 (mod p)`, and `d(n) = p - a(n)` is the `p`-defect (A271228). Wolfdieter Lang
conjectured (formula section, [WL]): if `p ≡ 1 (mod 3)`, write `p = A^2 + 3 B^2` with
`A = A001479(m+1)`, `B = A001480(m+1)` (positive integers); then
`a(n) = p ± sqrt(4p - 3 q^2)` where `q^2` is one of `(2B)^2`, `(A - B)^2`, `(A + B)^2`.
Equivalently, `4p - d^2 = 3 q^2` with `q ∈ {2B, A - B, A + B}`. (The three cases are automatically
mutually exclusive for prime `p`.) We state this for every prime `p ≡ 1 (mod 3)` and every
representation `p = A^2 + 3 B^2` with `A, B > 0` (such a representation is unique).

Conventions: solutions are counted as residue pairs `0 ≤ x, y < p`; `d` and the squares are taken
in `ℤ`.
-/

namespace OMA.S_oeis_a271227

/-- The number of solutions of `y^2 ≡ x^3 + 17 (mod p)` with `0 ≤ x, y < p`. -/
def numSol (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter
    fun xy : ℕ × ℕ => xy.2 ^ 2 % p = (xy.1 ^ 3 + 17) % p).card

theorem main :
    ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ A B : ℕ, 0 < A → 0 < B → p = A ^ 2 + 3 * B ^ 2 →
      (4 * (p : ℤ) - ((p : ℤ) - numSol p) ^ 2 = 3 * (2 * (B : ℤ)) ^ 2 ∨
        4 * (p : ℤ) - ((p : ℤ) - numSol p) ^ 2 = 3 * ((A : ℤ) - B) ^ 2 ∨
        4 * (p : ℤ) - ((p : ℤ) - numSol p) ^ 2 = 3 * ((A : ℤ) + B) ^ 2) := by
  sorry

end OMA.S_oeis_a271227
