import Mathlib

/-!
# arXiv 2201.09556: bounded prefix palindromic length implies ultimate periodicity

Source: https://arxiv.org/abs/2201.09556
Credit: Sudharsan Rajendiran

Prefix palindromic length of the Sierpinski word. The prefix palindromic length `p_u(n)` of an
infinite word `u` is the minimal number of concatenated palindromes needed to express the prefix of
length `n` of `u`. The conjecture (open since 2013, Frid, Puzynina and Zamboni) recalled in the paper
is that `p_u(n)` can be bounded only if `u` is ultimately periodic.

Conventions: an infinite word over a finite alphabet `α` is `u : ℕ → α`; its prefix of length `n` is
`List.ofFn fun i : Fin n => u i`. A palindrome is a nonempty list equal to its reverse.
`p_u` is bounded means: there is `C` such that every prefix is a concatenation of at most `C`
palindromes. Ultimately periodic means `u (n + P) = u n` for some `P > 0` and all `n ≥ N`.
-/

namespace OMA.S_arxiv_2201_09556

/-- The list `w` is a concatenation of at most `C` (nonempty) palindromes. -/
def HasPalFactorization {α : Type} (C : ℕ) (w : List α) : Prop :=
  ∃ L : List (List α), L.length ≤ C ∧ (∀ x ∈ L, x ≠ [] ∧ x.reverse = x) ∧ L.flatten = w

/-- The prefix palindromic length of `u` is bounded. -/
def BoundedPrefixPalLength {α : Type} (u : ℕ → α) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, HasPalFactorization C (List.ofFn fun i : Fin n => u i)

/-- `u` is ultimately periodic. -/
def UltPeriodic {α : Type} (u : ℕ → α) : Prop :=
  ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → u (n + P) = u n

theorem main :
    ∀ (α : Type) [Fintype α] (u : ℕ → α), BoundedPrefixPalLength u → UltPeriodic u := by
  sorry

end OMA.S_arxiv_2201_09556
