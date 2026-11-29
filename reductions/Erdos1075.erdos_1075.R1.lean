import FormalConjectures.ErdosProblems.«1075»

-- Reduction Erdos1075.erdos_1075.R1 of Erdős Problem 1075
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ density-jump and `Nat.findGreatest` reduction of Erdős Problem 1075

For every uniformity `r ≥ 3`:
1. Writing `c = (q + 1) / (q * r ^ r) > r⁻ʳ` (`q ≥ 1`) and discretizing `ε > 0` to `1 / k`
   (`k ≥ 1`) clears all denominators into pure-`ℕ` inequalities `(k + 1) * n ^ r ≤ k * r ^ r * H.card`
   and `(q + 1) * M ^ r ≤ q * r ^ r * (H.filter (· ⊆ S)).card`.
2. Using `Nat.findGreatest`, uniform existence of a dense `M`-vertex induced subhypergraph for all
   large `n ≥ N₀(M)` (for every `M ≥ M₀`) synthesizes a divergent size sequence `m : ℕ → ℕ` with
   `Tendsto m atTop atTop`.

This eliminates `∃ c : ℝ`, `∀ ε > 0`, `∃ m : ℕ → ℕ`, `Tendsto`, `Filter`, `ℝ`, `IsUniform`, and
`hypergraphInduce` completely.
-/

namespace OMA.R_Erdos1075_erdos_1075_R1

open Filter

/-- Bridge: rational `c = (q + 1) / (q * r ^ r)`, `ε = 1 / k` discretization, and
`Nat.findGreatest` synthesis of `m n → ∞` reduce `Erdos1075.erdos_1075` to pure-`ℕ` finite
hypergraph combinatorics. -/
def H1 : Prop :=
  (∀ r : ℕ, 3 ≤ r → ∃ q M₀ : ℕ, 1 ≤ q ∧
    ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, M₀ ≤ M → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ H : Finset (Finset (Fin n)),
        (∀ e ∈ H, e.card = r) →
        (k + 1) * n ^ r ≤ k * r ^ r * H.card →
        ∃ S : Finset (Fin n), S.card = M ∧
          (q + 1) * M ^ r ≤ q * r ^ r * (H.filter (· ⊆ S)).card) →
  ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
        H.IsUniform r → (1 + ε) * ((n : ℝ) / r) ^ r ≤ H.card →
          ∃ S : Finset (Fin n), S.card = m n ∧
            c * (S.card : ℝ) ^ r ≤ (H.hypergraphInduce S).card

/-- Open core: for every `r ≥ 3`, there exist `q ≥ 1` and `M₀` such that for all `k ≥ 1` and
`M ≥ M₀`, every sufficiently large `r`-uniform hypergraph `H` on `Fin n` with
`(k + 1) * n ^ r ≤ k * r ^ r * H.card` contains an `M`-vertex subset `S` spanning at least
`((q + 1) / (q * r ^ r)) * M ^ r` edges. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ q M₀ : ℕ, 1 ≤ q ∧
    ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, M₀ ≤ M → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ H : Finset (Finset (Fin n)),
        (∀ e ∈ H, e.card = r) →
        (k + 1) * n ^ r ≤ k * r ^ r * H.card →
        ∃ S : Finset (Fin n), S.card = M ∧
          (q + 1) * M ^ r ≤ q * r ^ r * (H.filter (· ⊆ S)).card

theorem main : H1 → H2 → type_of% @Erdos1075.erdos_1075 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1075_erdos_1075_R1
