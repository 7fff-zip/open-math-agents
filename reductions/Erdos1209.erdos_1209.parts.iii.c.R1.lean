import FormalConjectures.ErdosProblems.«1209»

-- Reduction Erdos1209.erdos_1209.parts.iii.c.R1 of Erdős Problem 1209 — iii(c)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Mod-30 residue-obstruction and trial-division reduction of Erdős Problem 1209 (iii)(c)

For every `k ≥ 2`, `2 ^ (2 ^ k)` satisfies `≡ 0 (mod 2)`, `≡ 1 (mod 3)`, and `≡ 1 (mod 5)`, so
`2 ^ (2 ^ k) ≡ 16 (mod 30)`. Consequently:
- Every witness `n` for which `n + 2 ^ (2 ^ k)` is infinitely often prime must satisfy
  `n % 2 = 1`, `n % 3 ≠ 2`, and `n % 5 ≠ 4` (otherwise `n + 2 ^ (2 ^ k)` is divisible by `2`, `3`,
  or `5` for every `k ≥ 2` and exceeds `5`).
- Conversely, for any such `n` and `k ≥ 2`, `n + 2 ^ (2 ^ k)` is automatically `≥ 17` and coprime
  to `30`, so primality reduces losslessly (via `Nat.minFac`) to having no prime divisor `p ≥ 7`
  with `p ^ 2 ≤ n + 2 ^ (2 ^ k)`.
-/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1

/-- Bridge: mod-2/3/5 Fermat-tower residue invariance and `Nat.minFac` trial-division bound reduce
`Erdos1209.erdos_1209.parts.iii.c` to excluding prime divisors `p ≥ 7` up to `√(n + 2^(2^k))`. -/
def H1 : Prop :=
  (∃ n : ℕ, n % 2 = 1 ∧ n % 3 ≠ 2 ∧ n % 5 ≠ 4 ∧
    ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ^ 2 ≤ n + 2 ^ (2 ^ k) → ¬ (p ∣ n + 2 ^ (2 ^ k))) →
  ∃ n : ℕ, {k : ℕ | (n + 2 ^ (2 ^ k)).Prime}.Infinite

/-- Open core: there exists `n` with `n % 2 = 1`, `n % 3 ≠ 2`, `n % 5 ≠ 4` such that for
arbitrarily large `k ≥ 2`, no prime `p ≥ 7` with `p ^ 2 ≤ n + 2 ^ (2 ^ k)` divides
`n + 2 ^ (2 ^ k)`. -/
def H2 : Prop :=
  ∃ n : ℕ, n % 2 = 1 ∧ n % 3 ≠ 2 ∧ n % 5 ≠ 4 ∧
    ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ^ 2 ≤ n + 2 ^ (2 ^ k) → ¬ (p ∣ n + 2 ^ (2 ^ k))

theorem main : H1 → H2 → type_of% @Erdos1209.erdos_1209.parts.iii.c :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1
