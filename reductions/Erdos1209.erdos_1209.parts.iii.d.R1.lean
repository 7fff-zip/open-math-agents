import FormalConjectures.ErdosProblems.«1209»

-- Reduction Erdos1209.erdos_1209.parts.iii.d.R1 of Erdős Problem 1209 — iii(d)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Mod-4 obstruction and odd-prime-square reduction of Erdős Problem 1209 (iii)(d)

For every `k ≥ 1`, `4 ∣ 2 ^ (2 ^ k)`. Consequently:
- Any `n` for which `n + 2 ^ (2 ^ k)` is squarefree for infinitely many `k` must satisfy
  `n % 4 ≠ 0` (otherwise `4 ∣ n + 2 ^ (2 ^ k)` for all `k ≥ 1`).
- Conversely, whenever `n % 4 ≠ 0` and `k ≥ 1`, `2 ^ 2 ∤ n + 2 ^ (2 ^ k)` holds unconditionally,
  and since `n + 2 ^ (2 ^ k) > 0`, `Squarefree (n + 2 ^ (2 ^ k))` reduces losslessly to having no
  odd prime divisor `p ≥ 3` with `p ^ 2 ≤ n + 2 ^ (2 ^ k)` and `p ^ 2 ∣ n + 2 ^ (2 ^ k)`.
-/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1

/-- Bridge: unconditional `4 ∤ n + 2 ^ (2 ^ k)` for `n % 4 ≠ 0, k ≥ 1` and bounded odd-prime
squarefree characterization reduce `Erdos1209.erdos_1209.parts.iii.d` to primes `p ≥ 3` with
`p ^ 2 ≤ n + 2 ^ (2 ^ k)`. -/
def H1 : Prop :=
  (∃ n : ℕ, n % 4 ≠ 0 ∧ ∀ K : ℕ, ∃ k : ℕ, max K 1 ≤ k ∧
    ∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 ≤ n + 2 ^ (2 ^ k) → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))) →
  ∃ n : ℕ, {k : ℕ | Squarefree (n + 2 ^ (2 ^ k))}.Infinite

/-- Open core: there exists `n` with `n % 4 ≠ 0` such that for arbitrarily large `k ≥ 1`, no odd
prime `p ≥ 3` with `p ^ 2 ≤ n + 2 ^ (2 ^ k)` satisfies `p ^ 2 ∣ n + 2 ^ (2 ^ k)`. -/
def H2 : Prop :=
  ∃ n : ℕ, n % 4 ≠ 0 ∧ ∀ K : ℕ, ∃ k : ℕ, max K 1 ≤ k ∧
    ∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 ≤ n + 2 ^ (2 ^ k) → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))

theorem main : H1 → H2 → type_of% @Erdos1209.erdos_1209.parts.iii.d :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1
