import FormalConjectures.ErdosProblems.«456»

-- Reduction Erdos456.erdos_456.parts.ii.R1 of Erdős Problem 456 (Part ii)
-- Credit: @Oceanswave

/-!
# Density-1 Diagonalization Reduction of Erdős Problem 456 (Part ii)

Reduces Erdős Problem 456(ii) (`∃ A` of natural density `1` on which `p n / m n → ∞`) into two
exact, lossless components via the Koopman–von Neumann / density-1 diagonalization lemma:
1. `H1`: **Pure-`ℕ` Density-1 Diagonalization & `0 < m n` Bridge** — proves `0 < Erdos456.m n` for
   all `n ≥ 1` (via Dirichlet's theorem on primes `≡ 1 [MOD n]`), constructs a monotone threshold
   schedule `T : ℕ → ℕ` and block index `blk n = Nat.findGreatest (fun k => T k ≤ n) n`, defines
   `A := {n | blk n * m n ≤ p n}`, proves `count (· ∉ A) N ≤ count (fun n => p n < blk N * m n) N ≤ N / blk N`
   (giving natural density 1), and deduces `p n / m n → ∞` along `atTop ⊓ 𝓟 A`.
2. `H2`: **Pure-`ℕ` Exceptional-Set Density-Zero Core** — eliminates `∃ A : Set ℕ`, `ℝ`, `Tendsto`,
   `Filter.inf`, and `Filter.principal`: for all `K, D ≥ 1`, eventually
   `D * Nat.count (fun n => Erdos456.p n < K * Erdos456.m n) N ≤ N`.
-/

namespace OMA.R_Erdos456_erdos_456_parts_ii_R1

open Nat Filter
open scoped Topology Classical

/-- Pure-`ℕ` density-1 diagonalization and `0 < m n` bridge: density-zero bounds on every
sublevel set `{n | p n < K * m n}` imply `Erdos456.erdos_456.parts.ii`. -/
def H1 : Prop :=
  (∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    D * Nat.count (fun n => Erdos456.p n < K * Erdos456.m n) N ≤ N) →
  ∃ A : Set ℕ, Tendsto (fun N => (Nat.count (· ∈ A) N : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (Erdos456.p n : ℝ) / (Erdos456.m n : ℝ)) (atTop ⊓ 𝓟 A) atTop

/-- Pure-`ℕ` exceptional-set density-zero core: for all `K, D ≥ 1`, there exists `N0` such that
for all `N ≥ N0`, `D * Nat.count (fun n => Erdos456.p n < K * Erdos456.m n) N ≤ N`. -/
def H2 : Prop :=
  ∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    D * Nat.count (fun n => Erdos456.p n < K * Erdos456.m n) N ≤ N

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos456_erdos_456_parts_ii_R1
