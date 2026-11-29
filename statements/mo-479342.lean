import Mathlib

/-!
# MathOverflow 479342: a family of polynomials related to integer partitions

Source: https://mathoverflow.net/questions/479342
Credit: Sudharsan Rajendiran

For `1 ≤ k ≤ n` let `p(n,k)` be the number of partitions of `n` into exactly `k` parts, and let
`p_n(x) = ∑_{k=1}^n p(n,k) x^(k-1)`. Zhi-Wei Sun conjectured (2024) that for every positive integer
`n` all coefficients of `p_{2n}(x)^2 - p_{2n-1}(x) p_{2n+1}(x)` are nonnegative (verified for
`n ≤ 50`). We state this conjecture.

Conventions: partitions are `Nat.Partition n`, the number of parts is `p.parts.card`; the polynomials
are in `ℤ[x]` and the claim is `0 ≤ coeff i` for every `i`.
-/

namespace OMA.S_mo_479342

/-- `p(n,k)`: the number of partitions of `n` into exactly `k` parts. -/
def pnk (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k)).card

/-- `p_n(x) = ∑_{k=1}^n p(n,k) x^(k-1)`. -/
noncomputable def pPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (pnk n k : ℤ) * Polynomial.X ^ (k - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ,
      0 ≤ (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff i := by
  sorry

end OMA.S_mo_479342
