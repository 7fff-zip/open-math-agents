import FormalConjectures.ErdosProblems.«313»

-- Reduction Erdos313.erdos_313.R1 of Erdős Problem 313
-- Credit: @Oceanswave

/-!
# Unique-Denominator & Pure-`ℕ` Cleared-Denominator Reduction of Erdős Problem 313

Reduces Erdős Problem 313 (`Erdos313.erdos313Solutions.Infinite`) into two exact, lossless
components:
1. `H1`: **Cleared-Denominator Product-Identity (`m = ∏ p ∈ P, p`) & Infinitude Bridge** —
   eliminates the denominator parameter `m` via the forced identity `m = ∏ p ∈ P, p`, divides the
   pure-`ℕ` equation `(∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p` by `∏ p ∈ P, p` in `ℚ` to
   obtain `∑ p ∈ P, (1 : ℚ) / p = 1 - 1 / m`, proves `P.Nonempty` and `2 ≤ m` for `∏ p ∈ P, p ≥ 2`,
   and proves `erdos313Solutions.Infinite` from unboundedness of `∏ p ∈ P, p`.
2. `H2`: **Pure-`ℕ` Primary-Pseudoperfect Prime-Set Core** — eliminates `m`, `ℚ`, division,
   `P.Nonempty`, and `Set.Infinite` completely: for every `N : ℕ`, there exists a finite set `P`
   of primes with `N ≤ ∏ p ∈ P, p` and `(∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p`.
-/

namespace OMA.R_Erdos313_erdos_313_R1

/-- Cleared-denominator product-identity (`m = ∏ p ∈ P, p`) and infinitude bridge: arbitrarily
large prime sets `P` satisfying `(∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p` imply
`Erdos313.erdos_313`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ P : Finset ℕ, N ≤ (∏ p ∈ P, p) ∧ (∀ p ∈ P, p.Prime) ∧
    (∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p) →
  Erdos313.erdos313Solutions.Infinite

/-- Pure-`ℕ` primary-pseudoperfect prime-set core: for every `N : ℕ`, there exists `P : Finset ℕ`
of primes with `N ≤ ∏ p ∈ P, p` and `(∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ P : Finset ℕ, N ≤ (∏ p ∈ P, p) ∧ (∀ p ∈ P, p.Prime) ∧
    (∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p

theorem main : H1 → H2 → type_of% @Erdos313.erdos_313 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos313_erdos_313_R1
