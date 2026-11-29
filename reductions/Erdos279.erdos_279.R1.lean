import FormalConjectures.ErdosProblems.«279»

-- Reduction Erdos279.erdos_279.R1 of Erdős Problem 279
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Residue-normalized quotient-free reduction of Erdős Problem 279

For any congruence assignment `b : ℕ → ℕ`, normalizing `a p = b p % p` automatically ensures
`a p < p` for every prime `p`. Under this normalization, `∃ t ≥ k, n = a p + t * p` is equivalent
by Euclidean division to `k * p ≤ n ∧ n % p = b p % p` (with unique quotient `t = n / p`).
This eliminates both the residue-range constraint `a p < p` and the existential quotient `∃ t ≥ k`.
-/

namespace OMA.R_Erdos279_erdos_279_R1

/-- Bridge: residue normalization `a p = b p % p` and Euclidean division `n = n % p + (n / p) * p`
reduce `Erdos279.erdos_279` to unconstrained residue assignments with `k * p ≤ n` and
`n % p = b p % p`. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ (b : ℕ → ℕ) (N : ℕ),
    ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ k * p ≤ n ∧ n % p = b p % p) →
  ∀ k : ℕ, k ≥ 3 →
    ∃ a : ℕ → ℕ, ∃ N : ℕ, (∀ p : ℕ, p.Prime → a p < p) ∧
      ∀ n ≥ N, ∃ p : ℕ, ∃ t ≥ k, p.Prime ∧ n = a p + t * p

/-- Open core: for every `k ≥ 3`, there exist `b : ℕ → ℕ` and `N : ℕ` such that every `n ≥ N`
satisfies `n % p = b p % p` for some prime `p` with `k * p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (b : ℕ → ℕ) (N : ℕ),
    ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ k * p ≤ n ∧ n % p = b p % p

theorem main : H1 → H2 → type_of% @Erdos279.erdos_279 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos279_erdos_279_R1
