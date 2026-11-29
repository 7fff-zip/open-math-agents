import Mathlib

/-!
# Parity unimodality of rational q-Catalan polynomials

Source: arXiv:1912.01829
Credit: @jarrettbranch

For coprime positive integers `m, n`, the rational `q`-Catalan polynomial is
`C_{m,n}(q) = [m+n choose n]_q / [m+n]_q`. The paper conjectures that these polynomials are
unimodal with respect to parity, *or equivalently, (1+q) C_{m,n}(q) is unimodal* (verified for
`m ≤ 5`).

Conventions:
* `[k]_q = 1 + q + ⋯ + q^{k-1}`, `[k]_q! = [1]_q ⋯ [k]_q`, and the Gaussian binomial is
  `[m+n]_q! / ([m]_q! [n]_q!)`; all divisions are exact and are computed in `ℚ[X]`.
* A polynomial `Σ a_i q^i` is unimodal if `a_0 ≤ ⋯ ≤ a_k ≥ a_{k+1} ≥ ⋯` for some `k` (the
  coefficients beyond the degree are `0`). Checked for coprime `m, n < 14`.
-/

namespace OMA.S_arxiv_1912_01829

open Polynomial

/-- `[k]_q`. -/
noncomputable def qint (k : ℕ) : ℚ[X] := ∑ i ∈ Finset.range k, X ^ i

/-- `[k]_q!`. -/
noncomputable def qfact (k : ℕ) : ℚ[X] := ∏ i ∈ Finset.Icc 1 k, qint i

/-- The rational `q`-Catalan polynomial `C_{m,n}(q)`. -/
noncomputable def C (m n : ℕ) : ℚ[X] := qfact (m + n) / (qfact m * qfact n) / qint (m + n)

/-- Unimodality of the coefficient sequence. -/
def Unimodal (p : ℚ[X]) : Prop :=
  ∃ k : ℕ, (∀ i < k, p.coeff i ≤ p.coeff (i + 1)) ∧ ∀ i, k ≤ i → p.coeff (i + 1) ≤ p.coeff i

/-- The conjecture of arXiv:1912.01829. -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → Unimodal ((1 + X) * C m n) := by
  sorry

end OMA.S_arxiv_1912_01829
