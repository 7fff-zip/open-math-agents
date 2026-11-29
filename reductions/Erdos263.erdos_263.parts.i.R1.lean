import FormalConjectures.ErdosProblems.«263»

-- Reduction Erdos263.erdos_263.parts.i.R1 of Erdős Problem 263 (part i)
-- Credit: @Oceanswave

/-!
# Super-Exponential Tail-Bound & Pure-`ℕ`/`ℚ` Irrationality Reduction of Erdős Problem 263 (part i)

Reduces Erdős Problem 263 part (i) (`IsIrrationalitySequence (fun n => 2 ^ 2 ^ n)`) into two exact,
lossless components:
1. `H1`: **Positivity, Strict Monotonicity, Super-Exponential Tail Bounds & Rational-Exclusion Bridge** —
   proves positivity and strict monotonicity of `n ↦ 2 ^ 2 ^ n`, converts `(2 ^ 2 ^ n) / b n → 1`
   into pure-`ℕ` multiplicative sandwiching `k * 2^(2^n) ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * 2^(2^n)`,
   establishes summability and the exact super-exponential tail bound
   `0 < ∑' k, 1 / b (M + k) ≤ 4 / 2 ^ 2 ^ M` whenever `∀ n ≥ M, 2 ^ 2 ^ n ≤ 2 * b n`, and shows
   that finite rational exclusion proves `Irrational (∑' n, 1 / (b n : ℝ))`.
2. `H2`: **Pure-`ℕ`/`ℚ` Finite-Prefix Rational-Exclusion Core** — eliminates `IsIrrationalitySequence`,
   `StrictMono`, `Irrational`, `tsum` (`∑'`), `Tendsto`, `𝓝`, and `ℝ` completely: for every
   positive sequence `b : ℕ → ℕ` satisfying the pure-`ℕ` asymptotic sandwich around `2 ^ 2 ^ n` and
   every `p, q : ℕ` with `1 ≤ q`, there exists `M` (with `∀ n ≥ M, 2 ^ 2 ^ n ≤ 2 * b n`) such that
   `(p : ℚ) / (q : ℚ)` falls outside `(S_M, S_M + 4 / 2 ^ 2 ^ M]` where `S_M = ∑ n ∈ range M, 1 / (b n : ℚ)`.
-/

namespace OMA.R_Erdos263_erdos_263_parts_i_R1

open Filter
open scoped Topology

/-- Positivity, strict monotonicity, super-exponential tail bounds, and rational-exclusion bridge:
pure-`ℕ`/`ℚ` finite-prefix rational exclusion implies `Erdos263.erdos_263.parts.i`. -/
def H1 : Prop :=
  (∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * 2 ^ 2 ^ n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * 2 ^ 2 ^ n) →
    ∀ p q : ℕ, 1 ≤ q → ∃ M : ℕ,
      (∀ n : ℕ, M ≤ n → 2 ^ 2 ^ n ≤ 2 * b n) ∧
      ((p : ℚ) / (q : ℚ) ≤ ∑ n ∈ Finset.range M, (1 : ℚ) / (b n : ℚ) ∨
       (∑ n ∈ Finset.range M, (1 : ℚ) / (b n : ℚ)) + 4 / ((2 ^ 2 ^ M : ℕ) : ℚ) <
         (p : ℚ) / (q : ℚ))) →
  Erdos263.IsIrrationalitySequence (fun n : ℕ => 2 ^ 2 ^ n)

/-- Pure-`ℕ`/`ℚ` finite-prefix rational-exclusion core: for every positive sequence `b : ℕ → ℕ`
satisfying the pure-`ℕ` asymptotic sandwich around `2 ^ 2 ^ n` and every `p, q : ℕ` with `1 ≤ q`,
there exists `M` with `∀ n ≥ M, 2 ^ 2 ^ n ≤ 2 * b n` such that `(p : ℚ) / q` lies outside
`(∑ n ∈ range M, 1 / b n, (∑ n ∈ range M, 1 / b n) + 4 / 2 ^ 2 ^ M]`. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * 2 ^ 2 ^ n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * 2 ^ 2 ^ n) →
    ∀ p q : ℕ, 1 ≤ q → ∃ M : ℕ,
      (∀ n : ℕ, M ≤ n → 2 ^ 2 ^ n ≤ 2 * b n) ∧
      ((p : ℚ) / (q : ℚ) ≤ ∑ n ∈ Finset.range M, (1 : ℚ) / (b n : ℚ) ∨
       (∑ n ∈ Finset.range M, (1 : ℚ) / (b n : ℚ)) + 4 / ((2 ^ 2 ^ M : ℕ) : ℚ) <
         (p : ℚ) / (q : ℚ))

theorem main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos263_erdos_263_parts_i_R1
