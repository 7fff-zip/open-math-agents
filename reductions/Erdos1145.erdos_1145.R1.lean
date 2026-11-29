import FormalConjectures.ErdosProblems.«1145»

-- Reduction Erdos1145.erdos_1145.R1 of Erdős Problem 1145
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ sequence-enumeration and convolution-free reduction of Erdős Problem 1145

Enumerating any infinite sets `A, B ⊆ ℕ` by `a = Nat.nth (· ∈ A)` and `b = Nat.nth (· ∈ B)` yields
strictly increasing sequences (`a n < a (n + 1)` and `b n < b (n + 1)`) such that:
1. `Tendsto (a n / b n) atTop (𝓝 1)` implies the pure-`ℕ` bilateral ratio bound
   `∀ k ≥ 1, ∃ N, ∀ n ≥ N, k * a n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * a n`.
2. `∀ᶠ n, n ∈ A + B` translates to `∃ N₀, ∀ n ≥ N₀, ∃ i j, a i + b j = n`.
3. Every index `i ≤ n` with `∃ j, a i + b j = n` injects via `i ↦ (a i, n - a i)` into the
   antidiagonal filter counted by `(𝟙_A ∗ 𝟙_B) n`, so unboundedness of
   `((Finset.range (n + 1)).filter fun i => ∃ j, a i + b j = n).card` yields
   `limsup (↑((𝟙_A ∗ 𝟙_B) n)) atTop = (⊤ : ℕ∞)`.

This eliminates `Set ℕ`, `Set.Infinite`, `Nat.nth`, `Tendsto`, `𝓝 1`, `ℝ`, `Pointwise +`,
`sumConv`, `limsup`, and `ℕ∞` completely.
-/

namespace OMA.R_Erdos1145_erdos_1145_R1

open scoped Classical

/-- Bridge: `Nat.nth` enumeration, ratio discretization, and `antidiagonal` injection reduce
`Erdos1145.erdos_1145` to a pure-`ℕ` representation-count unboundedness statement on strictly
increasing sequences `a, b : ℕ → ℕ`. -/
def H1 : Prop :=
  (∀ a b : ℕ → ℕ, (∀ n, a n < a (n + 1)) → (∀ n, b n < b (n + 1)) →
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * a n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * a n) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ i j : ℕ, a i + b j = n) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
      M ≤ ((Finset.range (n + 1)).filter fun i => ∃ j : ℕ, a i + b j = n).card) →
  Erdos1145.Erdos1145Prop

/-- Open core: for all strictly increasing `a, b : ℕ → ℕ` with `a n / b n → 1` (in pure-`ℕ` form)
such that every sufficiently large `n` is `a i + b j`, the representation count
`#{i ≤ n | ∃ j, a i + b j = n}` is unbounded. -/
def H2 : Prop :=
  ∀ a b : ℕ → ℕ, (∀ n, a n < a (n + 1)) → (∀ n, b n < b (n + 1)) →
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * a n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * a n) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ i j : ℕ, a i + b j = n) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
      M ≤ ((Finset.range (n + 1)).filter fun i => ∃ j : ℕ, a i + b j = n).card

theorem main : H1 → H2 → type_of% @Erdos1145.erdos_1145 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1145_erdos_1145_R1
