import Mathlib

/-!
# Inequality (2) of a question about the Lagarias inequality

Source: https://mathoverflow.net/questions/331228
Credit: @t1c1

For the cyclic group `C_n = ℤ/nℤ` with the word length `|g| = min(g, n - g)` for the generating
set `{±1}` (the Lee norm), let `H^L(C_n) = ∑_{g ∈ C_n} 1/(|g| + 1)`, and let
`L(x) = x + exp(x) log(x)` be the Lagarias function. The question asks whether inequality (2),
`H_n + 2 exp(H_n) log(H_n) ≤ L(H^L(C_n))` for every `n ≥ 7`, where `H_n` is the `n`-th harmonic
number, can be proved unconditionally. This file states (2).

Conventions: the elements of `C_n` are represented by `g = 0, …, n - 1`, so `|g| = min(g, n - g)`
with `|0| = 0`; `H_n` is Mathlib's `harmonic n = ∑_{i=1}^{n} 1/i`, cast to `ℝ`; `log` is the natural
logarithm.
-/

namespace OMA.S_mo_331228

/-- `H^L(C_n) = ∑_{g ∈ C_n} 1 / (|g| + 1)` with the Lee norm `|g| = min(g, n - g)`, `g = 0, …, n - 1`. -/
noncomputable def leeHarmonic (n : ℕ) : ℝ :=
  ∑ g ∈ Finset.range n, 1 / (((min g (n - g) : ℕ) : ℝ) + 1)

/-- The Lagarias function `L(x) = x + exp(x) log(x)`. -/
noncomputable def lagarias (x : ℝ) : ℝ := x + Real.exp x * Real.log x

theorem main : ∀ n : ℕ, 7 ≤ n →
    (harmonic n : ℝ) + 2 * Real.exp (harmonic n) * Real.log (harmonic n) ≤
      lagarias (leeHarmonic n) := by
  sorry

end OMA.S_mo_331228
