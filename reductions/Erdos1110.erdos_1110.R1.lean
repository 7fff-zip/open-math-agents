import FormalConjectures.ErdosProblems.«1110»

-- Reduction Erdos1110.erdos_1110.R1 of Erdős Problem 1110
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Recursive Euclid-product and exponent-antichain reduction of Erdős Problem 1110

For coprime integers `p > q ≥ 2` (`¬(p = 3 ∧ q = 2)`):
1. Both `0` (empty sum) and `1 = p^0 * q^0` are representable, so every non-representable `n`
   satisfies `2 ≤ n`.
2. Existence of an infinite pairwise coprime set of non-representable integers is equivalent to
   the single-step coprimality condition `∀ M ≥ 1, ∃ n, Nat.Coprime n M ∧ ¬Representable p q n`,
   via recursive construction `a k` coprime to `P k = ∏_{i < k} a i`.
3. Because `Nat.Coprime p q`, divisibility `p^k₁ * q^l₁ ∣ p^k₂ * q^l₂` corresponds to componentwise
   order `k₁ ≤ k₂ ∧ l₁ ≤ l₂`, eliminating `Erdos246.Gamma`, `Representable`, and `IsAntichain`.
-/

namespace OMA.R_Erdos1110_erdos_1110_R1

/-- Bridge: recursive Euclid-product construction and exponent-pair antichain unpacking reduce
`Erdos1110.erdos_1110` to single-step coprime non-representability. -/
def H1 : Prop :=
  (∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∀ M : ℕ, 1 ≤ M → ∃ n : ℕ, Nat.Coprime n M ∧
      ∀ E : Finset (ℕ × ℕ),
        (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬(u.1 ≤ v.1 ∧ u.2 ≤ v.2)) →
        ∑ u ∈ E, p ^ u.1 * q ^ u.2 ≠ n) →
  ∀ (p q : ℕ), q < p → 2 ≤ q →
    Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬ Erdos1110.Representable p q n

/-- Open core: for all coprime `p > q ≥ 2` with `(p, q) ≠ (3, 2)` and every `M ≥ 1`, there exists
`n` coprime to `M` that is not the sum of `p ^ u.1 * q ^ u.2` over any componentwise antichain
`E : Finset (ℕ × ℕ)`. -/
def H2 : Prop :=
  ∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∀ M : ℕ, 1 ≤ M → ∃ n : ℕ, Nat.Coprime n M ∧
      ∀ E : Finset (ℕ × ℕ),
        (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬(u.1 ≤ v.1 ∧ u.2 ≤ v.2)) →
        ∑ u ∈ E, p ^ u.1 * q ^ u.2 ≠ n

theorem main : H1 → H2 → type_of% @Erdos1110.erdos_1110 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1110_erdos_1110_R1
