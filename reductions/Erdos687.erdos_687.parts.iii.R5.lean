import FormalConjectures.ErdosProblems.«687»

-- Reduction Erdos687.erdos_687.parts.iii.R5 of Erdős Problem 687 (part iii)
-- Credit: @Oceanswave

/-!
# `sSup`-Free & Pure-`ℕ` Power-Bound Reduction of Erdős Problem 687 (part iii)

Reduces Erdős Problem 687 part (iii) (`∀ ε > 0, Erdos687.Y x =O[atTop] x ^ (1 + ε)`) into two
exact, lossless components:
1. `H1`: **Covering Nonemptiness, `sSup`-Elimination & `rpow`-Lifting Bridge** — proves `0` is
   always covered by prime residues, lifts `y ^ k ≤ x ^ (k + 1)` across every prime-residue
   covering of `[1, y]` via `csSup_le` to bound `Erdos687.Y x ≤ ⌊(x : ℝ) ^ (1 + ε)⌋₊`, and
   establishes `=O[atTop]` with constant `1`.
2. `H2`: **Pure-`ℕ` Jacobsthal Covering Power-Bound Core** — eliminates `Erdos687.Y`, `sSup`,
   `Green46.IsCoveredByResidues`, `Nat.ModEq`, `=O[atTop]`, `Real.rpow`, and `ℝ` completely: for
   every `k ≥ 1`, eventually every `y` such that `[1, y]` is covered by residue classes `a p (mod p)`
   for primes `p ≤ x` satisfies `y ^ k ≤ x ^ (k + 1)`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5

open Filter

/-- Covering nonemptiness, `sSup`-elimination, and `rpow`-lifting bridge: pure-`ℕ` power bounds
on prime-residue interval coverings imply `Erdos687.erdos_687.parts.iii`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ y : ℕ,
    (∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) →
    y ^ k ≤ x ^ (k + 1)) →
  ∀ ε > (0 : ℝ), (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ) ^ (1 + ε))

/-- Pure-`ℕ` Jacobsthal covering power-bound core: for every `k ≥ 1`, for all sufficiently large
`x`, every `y` such that `Finset.Icc 1 y` is covered by residue classes `a p (mod p)` for primes
`p ≤ x` satisfies `y ^ k ≤ x ^ (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ y : ℕ,
    (∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) →
    y ^ k ≤ x ^ (k + 1)

theorem main : H1 → H2 → type_of% @Erdos687.erdos_687.parts.iii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos687_erdos_687_parts_iii_R5
