import Mathlib

/-!
# A108628: n-th term of the crystal ball sequence for the A_{n+1} lattice

Source: https://oeis.org/A108628
Credit: @dogaozden

The entry's NAME defines the sequence as the n-th term of the crystal ball sequence for the
A_{n+1} lattice, n >= 0, with offset 0. The entry gives the closed form (listed in the FORMULA section and used by the
PARI/Mathematica/Magma/Sage programs):

  a(n) = Sum_{k = 0..n+1} C(n+1, k)^2 * C(n+k, k-1).

We take this formula as the definition of the sequence, since it is the entry's own computational
definition and reproduces the OEIS DATA 1, 7, 55, 471, 4251, 39733, ... exactly.

Claim (Peter Bala, Mar 24 2022, FORMULA section; the catalogue item for this entry):
  a(n) = Sum_{k = 0..n} binomial(n,k)*binomial(n+1,k)*binomial(n+k+1,k).

Formalization notes.
* The offset is 0 and a(0) = 1.
* `Nat.choose n k` is `C(n,k)`; for `k > n` it is 0. The entry's term `C(n+k, k-1)` at `k = 0`
  is `C(n, -1) = 0` by the standard convention. Lean's `Nat.choose (n + 0) (0 - 1)` would be
  `Nat.choose n 0 = 1` because `0 - 1 = 0` in truncated subtraction, so we guard the `k = 0`
  term explicitly to be `0`, matching the entry. This reproduces the OEIS DATA exactly.
* The theorem states Bala's identity for all n >= 0, exactly as written.
-/

namespace OMA.S_oeis_a108628

/-- The n-th term of the crystal ball sequence for the A_{n+1} lattice, defined by the entry's
formula `a(n) = Sum_{k = 0..n+1} C(n+1, k)^2 * C(n+k, k-1)`, with the `k = 0` term read as
`C(n, -1) = 0`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2),
    (Nat.choose (n + 1) k) ^ 2 * (if k = 0 then 0 else Nat.choose (n + k) (k - 1))

/-- Peter Bala's identity (Mar 24 2022): `a(n) = Sum_{k = 0..n} C(n,k) C(n+1,k) C(n+k+1,k)`. -/
theorem main : ∀ n : ℕ,
    a n = ∑ k ∈ Finset.range (n + 1),
      Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k := by
  sorry

end OMA.S_oeis_a108628
