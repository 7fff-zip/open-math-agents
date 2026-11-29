import FormalConjectures.ErdosProblems.«675»

-- Reduction Erdos675.erdos_675.parts.ii.R1 of Erdős Problem 675 — ii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ Boolean prime-coloring reduction of Erdős Problem 675 (ii)

Parameterizing a partition `P ⊔ Q` of the primes by a Boolean coloring `col : ℕ → Bool`
(`P = {p | p.Prime ∧ col p = true}`, `Q = {p | p.Prime ∧ col p = false}`), replacing `Real.log x`
by `Nat.log 2 x` via `Nat.log 2 x ≤ 2 * Real.log x`, unifying both `=O[atTop]` bounds into a
single integer constant `C ≥ 1`, and unpacking `composedOf P` via `Finset.primeFactors` reduces
Erdős Problem 675 (ii) losslessly to pure `ℕ` + `Bool` + `Finset` with no `ℝ`, `Real.log`,
`=O[atTop]`, `Set.ncard`, `composedOf`, or `HasTranslationProperty`.
-/

namespace OMA.R_Erdos675_erdos_675_parts_ii_R1

open Asymptotics Filter

/-- Bridge: Boolean prime coloring, `Nat.log 2 x ≤ 2 * Real.log x`, and `primeFactors` unpacking
reduce `Erdos675.erdos_675.parts.ii` to pure-`ℕ` counting and translation invariance. -/
def H1 : Prop :=
  (∃ (col : ℕ → Bool) (C N₀ : ℕ), 1 ≤ C ∧
    (∀ x : ℕ, N₀ ≤ x →
      x ≤ C * Nat.log 2 x * ((Finset.Icc 1 x).filter fun p => p.Prime ∧ col p = true).card ∧
      x ≤ C * Nat.log 2 x * ((Finset.Icc 1 x).filter fun p => p.Prime ∧ col p = false).card) ∧
    (∀ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
      ((∀ p ∈ a.primeFactors, col p = true) ↔ (∀ p ∈ (a + t).primeFactors, col p = true)))) →
  ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
      (fun x ↦ ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
    Erdos675.HasTranslationProperty (Erdos675.composedOf P)

/-- Open core: there exist a Boolean coloring `col : ℕ → Bool` and constants `C ≥ 1, N₀` such that
both prime color classes have `≥ x / (C * Nat.log 2 x)` primes in `[1, x]` for all `x ≥ N₀`, and
the set of positive integers whose prime factors are all colored `true` has the translation
property. -/
def H2 : Prop :=
  ∃ (col : ℕ → Bool) (C N₀ : ℕ), 1 ≤ C ∧
    (∀ x : ℕ, N₀ ≤ x →
      x ≤ C * Nat.log 2 x * ((Finset.Icc 1 x).filter fun p => p.Prime ∧ col p = true).card ∧
      x ≤ C * Nat.log 2 x * ((Finset.Icc 1 x).filter fun p => p.Prime ∧ col p = false).card) ∧
    (∀ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
      ((∀ p ∈ a.primeFactors, col p = true) ↔ (∀ p ∈ (a + t).primeFactors, col p = true)))

theorem main : H1 → H2 → type_of% @Erdos675.erdos_675.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos675_erdos_675_parts_ii_R1
