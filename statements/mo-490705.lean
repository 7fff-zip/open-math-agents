import Mathlib

/-!
# MathOverflow 490705: argsorts of 0/1-coefficient polynomial evaluations

Source: https://mathoverflow.net/questions/490705
Credit: Sudharsan Rajendiran

For `s = (s_1, ..., s_N) ∈ ℝ^N` with distinct entries, `l(s)` is its argsort: the permutation with
`s_{l^{-1}(1)} < ... < s_{l^{-1}(N)}`, i.e. `l(s)_i` is the rank of `s_i`. Let `𝒫₀` be the set of
polynomials `∑_{k=1}^d a_k x^k` with `a_k ∈ {0,1}`, and `𝒫_s = {(p(s_1), ..., p(s_N)) : p ∈ 𝒫₀}`. The
question asks whether for every `N` there is such an `s` for which `{l(y) : y ∈ 𝒫_s}` contains all
permutations of `{1, ..., N}`. We state the affirmative answer.

Conventions: indices are `Fin N`; a polynomial in `𝒫₀` is `x ↦ ∑_{k ∈ K} x^k` for a finite set `K` of
positive exponents. The argsort of `y` equals the permutation `σ` exactly when
`y i < y j ↔ σ i < σ j` for all `i, j` (this forces the entries of `y` to be distinct, so `l(y)` is
defined).
-/

namespace OMA.S_mo_490705

/-- The value at `x` of the 0/1-coefficient polynomial with exponent set `K`. -/
def evalP (K : Finset ℕ) (x : ℝ) : ℝ := ∑ k ∈ K, x ^ k

theorem main :
    ∀ N : ℕ, ∃ s : Fin N → ℝ, Function.Injective s ∧
      ∀ σ : Equiv.Perm (Fin N), ∃ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k) ∧
        ∀ i j : Fin N, evalP K (s i) < evalP K (s j) ↔ σ i < σ j := by
  sorry

end OMA.S_mo_490705
