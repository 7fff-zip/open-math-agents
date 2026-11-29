import FormalConjectures.ErdosProblems.«456»

-- Reduction Erdos456.erdos_456.parts.i.R1 of Erdős Problem 456 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ dual-`sInf` elimination reduction of Erdős Problem 456 (i)

Since `m n ≤ p n` always (`Erdos456.erdos_456.variants.mn_leq_pn`), an integer `n ≥ 1` fails
`m n < p n` iff `m n = p n`, i.e., every `k > 0` with `n ∣ φ(k)` is at least the smallest prime
`q ≡ 1 (mod n)` (`∃ q ≤ k, q.Prime ∧ n ∣ q - 1`). Expressing density 1 of `{n | m n < p n}` via
zero density of this complement eliminates both `sInf` definitions (`Erdos456.m`, `Erdos456.p`),
`Nat.ModEq`, `Nat.count`, `ℝ`, `Tendsto`, and `𝓝 1` completely.
-/

namespace OMA.R_Erdos456_erdos_456_parts_i_R1

open Nat Filter
open scoped Topology Classical

/-- Bridge: dual `sInf` elimination via Dirichlet's theorem and complement counting reduce
`Erdos456.erdos_456.parts.i` to pure-`ℕ` zero-density of `m n = p n`. -/
def H1 : Prop :=
  (∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    M * ((Finset.range N).filter fun n =>
      ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)).card ≤ N) →
  Tendsto (fun N ↦ (Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N : ℝ) / (N : ℝ)) atTop (𝓝 1)

/-- Open core: for every `M ≥ 1`, for all sufficiently large `N`, at most `N / M` integers
`n < N` satisfy that every `k > 0` with `n ∣ φ(k)` is at least some prime `q` with `n ∣ q - 1`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    M * ((Finset.range N).filter fun n =>
      ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)).card ≤ N

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos456_erdos_456_parts_i_R1
