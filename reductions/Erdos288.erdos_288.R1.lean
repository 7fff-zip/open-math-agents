import FormalConjectures.ErdosProblems.«288»

-- Reduction Erdos288.erdos_288.R1 of Erdős Problem 288
-- Credit: @Oceanswave

/-!
# Symmetry-Broken & Pure-`ℕ` Divisibility Boundedness Reduction of Erdős Problem 288

Reduces Erdős Problem 288
(`Set.Finite { I : Fin 2 → ℕ+ × ℕ+ | ∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+, (∑ j, ∑ m ∈ Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }`)
into two exact, lossless components:
1. `H1`: **Cleared-Denominator Harmonic Divisibility, Interval-Swap Symmetry & Finite-Box Embedding Bridge** —
   clears denominators by `P = (∏ m ∈ Icc a₁ b₁, m) * (∏ m ∈ Icc a₂ b₂, m)` to show integrality of
   the sum of two harmonic interval sums implies `P ∣ (∑_{Icc a₁ b₁} P / m) + (∑_{Icc a₂ b₂} P / m)`,
   applies swap symmetry `a₁ ≤ a₂` vs `a₂ ≤ a₁` to deduce a uniform upper bound `b₁, b₂ ≤ B`, and
   embeds the solution set injectively into a finite product box of `(ℕ+ × ℕ+) × (ℕ+ × ℕ+)` to prove `Set.Finite`.
2. `H2`: **Symmetry-Broken Pure-`ℕ` Divisibility-Bound Core** — eliminates `Set.Finite`, `Fin 2`,
   `ℕ+`, `Set.Icc`, `ℚ`, and rational inversion completely: there exists `B : ℕ` such that every
   `1 ≤ a₁ ≤ b₁`, `1 ≤ a₂ ≤ b₂` with `a₁ ≤ a₂` satisfying `P ∣ (∑_{Icc a₁ b₁} P / m) + (∑_{Icc a₂ b₂} P / m)`
   satisfies `b₁ ≤ B ∧ b₂ ≤ B`.
-/

namespace OMA.R_Erdos288_erdos_288_R1

/-- Cleared-denominator harmonic divisibility, interval-swap symmetry, and finite-box embedding
bridge: a uniform pure-`ℕ` upper bound on symmetry-broken solutions implies `Erdos288.erdos_288`. -/
def H1 : Prop :=
  (∃ B : ℕ, ∀ a₁ b₁ a₂ b₂ : ℕ, 1 ≤ a₁ → a₁ ≤ b₁ → 1 ≤ a₂ → a₂ ≤ b₂ → a₁ ≤ a₂ →
    let P := (∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m)
    P ∣ (∑ m ∈ Finset.Icc a₁ b₁, P / m) + (∑ m ∈ Finset.Icc a₂ b₂, P / m) →
    b₁ ≤ B ∧ b₂ ≤ B) →
  Set.Finite { I : Fin 2 → ℕ+ × ℕ+ |
    ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n }

/-- Symmetry-broken pure-`ℕ` divisibility-bound core: there exists `B : ℕ` bounding `b₁` and `b₂`
for all `1 ≤ a₁ ≤ b₁`, `1 ≤ a₂ ≤ b₂` with `a₁ ≤ a₂` whose cleared-denominator two-interval
harmonic sum is divisible by `P = (∏ m ∈ Icc a₁ b₁, m) * (∏ m ∈ Icc a₂ b₂, m)`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a₁ b₁ a₂ b₂ : ℕ, 1 ≤ a₁ → a₁ ≤ b₁ → 1 ≤ a₂ → a₂ ≤ b₂ → a₁ ≤ a₂ →
    let P := (∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m)
    P ∣ (∑ m ∈ Finset.Icc a₁ b₁, P / m) + (∑ m ∈ Finset.Icc a₂ b₂, P / m) →
    b₁ ≤ B ∧ b₂ ≤ B

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos288_erdos_288_R1
