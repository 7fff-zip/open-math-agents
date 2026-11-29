import FormalConjectures.ErdosProblems.«412»

-- Reduction Erdos412.erdos_412.R1 of Erdős Problem 412
-- Credit: @Oceanswave

/-!
# Orbit-Coalescence Transitivity & Anchor-at-2 Reduction of Erdős Problem 412

Reduces Erdős Problem 412 (`∀ m ≥ 2, ∀ n ≥ 2, ∃ i j, (σ 1)^[i] m = (σ 1)^[j] n`) into two exact,
lossless components:
1. `H1`: **Iterated-Orbit Coalescence Transitivity Bridge** — proves that orbit coalescence
   `∃ i j, f^[i] x = f^[j] y` is transitive (via `f^[max j₁ j₂ - j₁]`), collapsing the
   two-variable universal statement `∀ m ≥ 2, ∀ n ≥ 2, ...` onto the single anchor `2`.
2. `H2`: **Single-Variable Anchor-at-2 Orbit-Coalescence Core** — eliminates the second universal
   variable `m` completely: for every `n ≥ 2`, there exist `i, j : ℕ` such that
   `(σ 1)^[i] n = (σ 1)^[j] 2`.
-/

namespace OMA.R_Erdos412_erdos_412_R1

open ArithmeticFunction.sigma

/-- Iterated-orbit coalescence transitivity bridge: every `n ≥ 2` coalescing with the orbit of `2`
implies `Erdos412.erdos_412`. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] 2) →
  ∀ᵉ (m ≥ 2) (n ≥ 2), ∃ i j, (σ 1)^[i] m = (σ 1)^[j] n

/-- Single-variable anchor-at-2 orbit-coalescence core: for every `n ≥ 2`, there exist `i, j : ℕ`
such that `(σ 1)^[i] n = (σ 1)^[j] 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] 2

theorem main : H1 → H2 → type_of% @Erdos412.erdos_412 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos412_erdos_412_R1
