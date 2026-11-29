import FormalConjectures.ErdosProblems.«282»

-- Reduction Erdos282.erdos_282.R1 of Erdős Problem 282
-- Credit: @Oceanswave

/-!
# Absorbing-Zero Invariant & Coprime-Pair Finite-Termination Reduction of Erdős Problem 282

Reduces Erdős Problem 282
(`∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0`)
into two exact, lossless components:
1. `H1`: **Absorbing-Zero Inductive Invariant & Reduced-Fraction Decomposition Bridge** — proves by
   induction on `t` (uniformly over all denominator sets `A` and remainders `x`) that once
   `greedyUnitFractionRem A x t = 0`, it remains `0` for all `t' ≥ t`, hence
   `greedyUnitFractionRem A x =ᶠ[atTop] 0` follows from single-step termination `∃ t, rem t = 0`;
   decomposes any `x ∈ Set.Ioo 0 1` with `Odd x.den` into coprime naturals `0 < a < b` with `Odd b`.
2. `H2`: **Finite-Step Coprime Odd-Denominator Termination Core** — eliminates `=ᶠ[atTop]`,
   `Filter.atTop`, `Set.Ioo`, and `x.den` completely: for all coprime `a, b : ℕ` with `0 < a < b`
   and `Odd b`, there exists `t : ℕ` with
   `Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0`.
-/

namespace OMA.R_Erdos282_erdos_282_R1

open Filter

/-- Absorbing-zero inductive invariant and reduced-fraction decomposition bridge: finite-step
termination for coprime `0 < a < b` with `Odd b` implies `Erdos282.erdos_282`. -/
def H1 : Prop :=
  (∀ a b : ℕ, 0 < a → a < b → Odd b → Nat.Coprime a b →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0) →
  ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den →
    Erdos282.greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0

/-- Finite-step coprime odd-denominator termination core: for all coprime `a, b : ℕ` with
`0 < a < b` and `Odd b`, there exists `t : ℕ` such that
`Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → Odd b → Nat.Coprime a b →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

theorem main : H1 → H2 → type_of% @Erdos282.erdos_282 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos282_erdos_282_R1
