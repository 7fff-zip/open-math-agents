import FormalConjectures.ErdosProblems.«685»

-- Reduction Erdos685.erdos_685.parts.ii.R1 of Erdős Problem 685 (Part ii)
-- Credit: @Oceanswave

/-!
# `rpow`-Elimination, `ε ≥ 1` Vacuity & Integer-Exponent Reduction of Erdős Problem 685 (Part ii)

Reduces Erdős Problem 685(ii) (`∃ c > 0, ∀ ε > 0, ∀ δ > 0, ∀ᶠ n, ∀ k ∈ [(log n)^c, n^(1-ε)], |ω(C(n,k)) - k ∑ 1/p| ≤ δ k ∑ 1/p`)
into two exact, lossless components:
1. `H1`: **Natural-Exponent Lifting, `ε ≥ 1` Vacuity & `rpow`-Elimination Bridge** — sets `c = m : ℝ`,
   handles all `ε ≥ 1` vacuously (for large `n`, `n ^ (1 - ε) ≤ 1 < (log n) ^ m`), converts
   `k ≤ n ^ (1 - 1 / a)` into the pure-`ℕ` power condition `k ^ a ≤ n ^ (a - 1)` for `a ≥ 2`,
   and unfolds `ω (n.choose k)` to `(n.choose k).primeFactors.card`.
2. `H2`: **`rpow`-Free Integer-Parameter Core** — eliminates `c : ℝ`, `ε, δ : ℝ`, `rpow`, and `ω`:
   there exists `m ≥ 1` such that for all `a ≥ 2, b ≥ 1`, eventually every `k` with
   `(Real.log n) ^ m ≤ k` and `k ^ a ≤ n ^ (a - 1)` satisfies the `(1 / b)`-relative estimate.
-/

namespace OMA.R_Erdos685_erdos_685_parts_ii_R1

open Filter
open scoped ArithmeticFunction.omega Classical

/-- Natural-exponent lifting, `ε ≥ 1` vacuity, and `rpow`-elimination bridge: `rpow`-free
integer-parameter estimates on `(n.choose k).primeFactors.card` imply
`Erdos685.erdos_685.parts.ii`. -/
def H1 : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ ∀ a b : ℕ, 2 ≤ a → 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
    (Real.log (n : ℝ)) ^ m ≤ (k : ℝ) → k ^ a ≤ n ^ (a - 1) →
      |((n.choose k).primeFactors.card : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
        (1 / (b : ℝ)) * ((k : ℝ) * Erdos685.primeRecipSum k n)) →
  ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    Real.log (n : ℝ) ^ c ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
        δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

/-- `rpow`-free integer-parameter core: there exists `m ≥ 1` such that for all `a ≥ 2, b ≥ 1`,
for all sufficiently large `n` and all `k` with `(log n) ^ m ≤ k` and `k ^ a ≤ n ^ (a - 1)`,
`|(n.choose k).primeFactors.card - k * primeRecipSum k n| ≤ (1 / b) * (k * primeRecipSum k n)`. -/
def H2 : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ a b : ℕ, 2 ≤ a → 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
    (Real.log (n : ℝ)) ^ m ≤ (k : ℝ) → k ^ a ≤ n ^ (a - 1) →
      |((n.choose k).primeFactors.card : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
        (1 / (b : ℝ)) * ((k : ℝ) * Erdos685.primeRecipSum k n)

theorem main : H1 → H2 → type_of% @Erdos685.erdos_685.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos685_erdos_685_parts_ii_R1
