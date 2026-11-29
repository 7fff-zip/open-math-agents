import FormalConjectures.ErdosProblems.«445»

-- Reduction Erdos445.erdos_445.R1 of Erdős Problem 445
-- Credit: @Oceanswave

/-!
# Modular-Periodicity & Pure-`ℕ` Power-Window Reduction of Erdős Problem 445

Reduces Erdős Problem 445
(`∀ c > 1 / 2, ∀ᶠ p in atTop, p.Prime → ∀ n : ℕ, Erdos445.Erdos445Prop c p n`) into two exact,
lossless components:
1. `H1`: **Periodicity Reduction (`n ↦ n % p`) & `rpow`-Free Window-Lifting Bridge** — reduces the
   unbounded shift `n : ℕ` modulo `p` to `r = n % p < p` (lifting witnesses `a', b'` by adding
   `p * (n / p)`, preserving modular inverses `a * b ≡ 1 [MOD p]` and gap lengths `a - n`), and
   lifts pure-`ℕ` power bounds `(a' - r) ^ (2 * k) < p ^ (k + 1)` into `(a : ℝ) < n + p ^ c` for
   arbitrary `c > 1 / 2`.
2. `H2`: **Pure-`ℕ` Bounded-Shift Modular-Inverse Window Core** — eliminates `c : ℝ`, `Real.rpow`,
   `ℝ`, `Erdos445Prop`, `Filter.atTop`, and shifts `n ≥ p` completely: for every `k ≥ 1`,
   eventually for every prime `p` and every `r < p`, there exist `a, b > r` with
   `(a - r) ^ (2 * k) < p ^ (k + 1)`, `(b - r) ^ (2 * k) < p ^ (k + 1)`, and `a * b ≡ 1 [MOD p]`.
-/

namespace OMA.R_Erdos445_erdos_445_R1

open Filter

/-- Periodicity reduction (`n ↦ n % p`) and `rpow`-free window-lifting bridge: pure-`ℕ` modular
inverse pairs in short windows starting at `r < p` imply `Erdos445.erdos_445`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * k) < p ^ (k + 1) ∧
      r < b ∧ (b - r) ^ (2 * k) < p ^ (k + 1) ∧ a * b ≡ 1 [MOD p]) →
  ∀ c : ℝ, c > 1 / 2 → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, Erdos445.Erdos445Prop c p n

/-- Pure-`ℕ` bounded-shift modular-inverse window core: for every `k ≥ 1`, for all sufficiently
large primes `p` and every `r < p`, there exist `a, b > r` with `(a - r) ^ (2 * k) < p ^ (k + 1)`,
`(b - r) ^ (2 * k) < p ^ (k + 1)`, and `a * b ≡ 1 [MOD p]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * k) < p ^ (k + 1) ∧
      r < b ∧ (b - r) ^ (2 * k) < p ^ (k + 1) ∧ a * b ≡ 1 [MOD p]

theorem main : H1 → H2 → type_of% @Erdos445.erdos_445 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos445_erdos_445_R1
