import FormalConjectures.ErdosProblems.«1209»

-- Reduction Erdos1209.erdos_1209.parts.iii.b.R1 of Erdős Problem 1209 — iii(b)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Mod-2 and mod-9 residue-obstruction reduction of Erdős Problem 1209 (iii)(b)

For every `k : ℕ`, `2 ^ (2 ^ k)` is even (`2 ^ k ≥ 1`) and satisfies `2 ^ (2 ^ k) % 9 ∈ {2, 4, 7}`
(with `2` at `k = 0`, and alternating `4, 7, 4, 7, ...` for `k ≥ 1`). Consequently:
- Every valid witness `n` to `∀ k, Squarefree (n + 2 ^ (2 ^ k))` must be odd (`n = 2 * m + 1`)
  and satisfy `n % 9 ∉ {2, 5, 7}` (otherwise `4 ∣ n + 2` or `4 ∣ n + 4`, or `9 ∣ n + 2^(2^k)` for
  some `k ∈ {0, 1, 2}`).
- Conversely, for any `n = 2 * m + 1` with `n % 9 ∉ {2, 5, 7}`, both `2^2 ∤ n + 2 ^ (2 ^ k)` and
  `3^2 ∤ n + 2 ^ (2 ^ k)` hold unconditionally for all `k`, reducing `Squarefree` losslessly to
  primes `p ≥ 5`.
-/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1

/-- Bridge: unconditional `2^2`-free and `3^2`-free modular proofs for odd `n = 2 * m + 1` with
`n % 9 ∉ {2, 5, 7}` reduce `Erdos1209.erdos_1209.parts.iii.b` to checking primes `p ≥ 5`. -/
def H1 : Prop :=
  (∃ m : ℕ, (2 * m + 1) % 9 ≠ 2 ∧ (2 * m + 1) % 9 ≠ 5 ∧ (2 * m + 1) % 9 ≠ 7 ∧
    ∀ k p : ℕ, p.Prime → 5 ≤ p → ¬ (p ^ 2 ∣ (2 * m + 1) + 2 ^ (2 ^ k))) →
  ∃ n : ℕ, ∀ k : ℕ, Squarefree (n + 2 ^ (2 ^ k))

/-- Open core: there exists `m : ℕ` with `(2 * m + 1) % 9 ∉ {2, 5, 7}` such that no prime square
`p ^ 2` with `p ≥ 5` divides `(2 * m + 1) + 2 ^ (2 ^ k)` for any `k : ℕ`. -/
def H2 : Prop :=
  ∃ m : ℕ, (2 * m + 1) % 9 ≠ 2 ∧ (2 * m + 1) % 9 ≠ 5 ∧ (2 * m + 1) % 9 ≠ 7 ∧
    ∀ k p : ℕ, p.Prime → 5 ≤ p → ¬ (p ^ 2 ∣ (2 * m + 1) + 2 ^ (2 ^ k))

theorem main : H1 → H2 → type_of% @Erdos1209.erdos_1209.parts.iii.b :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1
