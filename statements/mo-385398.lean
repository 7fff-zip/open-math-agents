import Mathlib

/-!
# A Vandermonde-type determinant summed over permutations is nonzero

Source: https://mathoverflow.net/questions/385398
Credit: Sudharsan Rajendiran

For indeterminates `a_1, ..., a_n` let
`D_n = ∑_{σ ∈ S_n} sgn(σ) det(M_σ)`, where `M_σ` is the `n × n` matrix whose `k`-th row is
`(1, d_k, d_k^2, ..., d_k^{n-1})` with `d_k = a_{σ(k)} - a_{σ(k-1)}` and `a_{σ(0)} = 0`.
`D_n` is an alternating polynomial of the same degree as the Vandermonde polynomial `V_n`, so
`D_n = c(n) V_n` for a constant `c(n)` (computed: `3, 6, 10, -1260, -28224, -352800` for
`n = 2, ..., 7`). The question asks (besides a closed form) whether `c(n)` is nonzero for all `n`.
We state the affirmative answer in the equivalent form `D_n ≠ 0` for every `n ≥ 1`.

Conventions: the indeterminates are `X i` for `i : Fin n` in `MvPolynomial (Fin n) ℚ`, with
rows indexed by `k : Fin n` (the paper's `k = 1, ..., n` shifted to `0, ..., n-1`), so
`d_k = X (σ k) - X (σ (k - 1))` for `k ≠ 0` and `d_0 = X (σ 0)`. The matrix `M_σ` is
`Matrix.vandermonde d`, whose entry `(k, j)` is `d_k ^ j`.
-/

namespace OMA.S_mo_385398

open MvPolynomial

/-- The differences `d_k = a_{σ(k)} - a_{σ(k-1)}`, with `a_{σ(-1)} = 0` in `0`-based indexing. -/
noncomputable def diffs (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n) : MvPolynomial (Fin n) ℚ :=
  X (σ k) - if h : (k : ℕ) = 0 then 0 else X (σ ⟨k - 1, by omega⟩)

/-- `D_n = ∑_σ sgn(σ) det(M_σ)`. -/
noncomputable def D (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℚ) *
    (Matrix.vandermonde (diffs n σ)).det

/-- `c(n) ≠ 0` for every `n ≥ 1`, stated as `D_n ≠ 0`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → D n ≠ 0 := by
  sorry

end OMA.S_mo_385398
