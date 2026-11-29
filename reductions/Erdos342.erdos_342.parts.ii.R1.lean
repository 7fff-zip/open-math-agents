import FormalConjectures.ErdosProblems.«342»

-- Reduction Erdos342.erdos_342.parts.ii.R1 of Erdős Problem 342 (Part ii)
-- Credit: @Oceanswave

/-!
# Ulam Uniqueness & Quasi-Linear Block-AP Reduction of Erdős Problem 342 (Part ii)

Reduces Erdős Problem 342(ii) (eventual periodicity of the differences `a (n + 1) - a n` of the
Ulam sequence) into two exact, lossless components:
1. `H1`: **Ulam-Sequence Uniqueness & Quasi-Linear Difference Bridge** — proves by strong
   induction from `Erdos342.IsUlamSequence` that the Ulam sequence is unique, and that eventual
   quasi-linearity `a (M + q * p + r) = a (M + r) + q * D` implies eventual `p`-periodicity of
   the integer first differences `a (m + 1) - a m`.
2. `H2`: **Pure-`ℕ` Quasi-Linear Block-AP Core** — eliminates `ℤ`, subtraction, and `Filter.atTop`:
   there exists an Ulam sequence `a` and positive `p, D` plus threshold `M` such that
   `a (M + q * p + r) = a (M + r) + q * D` for all `q, r : ℕ`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_ii_R1

open Filter
open scoped Classical

/-- Ulam-sequence uniqueness and quasi-linear difference bridge: existence of an Ulam sequence
satisfying the pure-`ℕ` quasi-linear block-AP identity `a (M + q * p + r) = a (M + r) + q * D`
implies `Erdos342.erdos_342.parts.ii`. -/
def H1 : Prop :=
  (∃ a : ℕ → ℕ, Erdos342.IsUlamSequence a ∧
    ∃ p M D : ℕ, 0 < p ∧ 0 < D ∧ ∀ q r : ℕ, a (M + q * p + r) = a (M + r) + q * D) →
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    let d (n : ℕ) : ℤ := (a (n + 1) : ℤ) - (a n : ℤ)
    ∃ p > 0, ∀ᶠ m in atTop, d (m + p) = d m

/-- Pure-`ℕ` quasi-linear block-AP core: there exists an Ulam sequence `a` and parameters
`p > 0`, `D > 0`, `M` with `a (M + q * p + r) = a (M + r) + q * D` for all `q, r`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, Erdos342.IsUlamSequence a ∧
    ∃ p M D : ℕ, 0 < p ∧ 0 < D ∧ ∀ q r : ℕ, a (M + q * p + r) = a (M + r) + q * D

theorem main : H1 → H2 → type_of% @Erdos342.erdos_342.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos342_erdos_342_parts_ii_R1
