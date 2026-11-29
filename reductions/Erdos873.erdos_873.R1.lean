import FormalConjectures.ErdosProblems.«873»

-- Reduction Erdos873.erdos_873.R1 of Erdős Problem 873
-- Credit: @Oceanswave

/-!
# Finiteness, `k`-Antitonicity & Eventual Dyadic-Scale Reduction of Erdős Problem 873

Reduces Erdős Problem 873 (`∀ a ε > 0, 0 < a 0 → StrictMono a → ∃ k, ∀ X > 0, F a X k < (X^ε).toEReal`)
into two exact, lossless components:
1. `H1`: **Finiteness, `k`-Boosting & Dyadic-Scale Bridge** — eliminates `EReal`, `ℕ∞`, `Set.encard`,
   real `X`, small-`X` universal quantification (by boosting `k` to `max k (2 ^ M)`, forcing
   `lcm ≥ k ≥ X` and hence `F a X k = 0` for all `X ≤ 2 ^ M`), and real `ε` (via `1 / d`).
2. `H2`: **Eventual Dyadic `Finset`-Count Core** — for every strictly increasing `a : ℕ → ℕ` with
   `0 < a 0` and integer `d ≥ 1`, there exists `k` such that eventually in `m`,
   `# {i < 2 ^ m | lcm_{j < k} a (i + j) < 2 ^ m} < (2 ^ m) ^ (1 / d)`.
-/

namespace OMA.R_Erdos873_erdos_873_R1

open Filter
open scoped Classical

/-- Finiteness, `k`-boosting, and eventual dyadic-scale bridge: eventual `Finset`-count bounds on
powers of two `2 ^ m` at exponents `1 / d` imply the all-`X > 0` `EReal` statement
`Erdos873.erdos_873`. -/
def H1 : Prop :=
  (∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
      (((Finset.range (2 ^ m)).filter (fun i =>
        (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
          ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) →
  ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

/-- Eventual dyadic `Finset`-count core: for every strictly increasing positive sequence `a` and
every integer `d ≥ 1`, there exists `k` such that for all sufficiently large `m`, fewer than
`(2 ^ m) ^ (1 / d)` indices `i < 2 ^ m` satisfy `lcm(a_i, …, a_{i+k-1}) < 2 ^ m`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
      (((Finset.range (2 ^ m)).filter (fun i =>
        (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
          ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))

theorem main : H1 → H2 → type_of% @Erdos873.erdos_873 := by
  intro h1 h2 a ε hε ha0 hmono
  exact h1 h2 a ε hε ha0 hmono

end OMA.R_Erdos873_erdos_873_R1
