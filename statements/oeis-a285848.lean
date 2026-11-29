import Mathlib

/-!
# OEIS A285848: earliest sequence with pairwise coprime iterates

Source: https://oeis.org/A285848
Credit: Sudharsan Rajendiran

A285848 is the lexicographically earliest sequence of distinct positive terms such that for any
n > 0 and i > j >= 0, gcd(a^i(n), a^j(n)) = 1, where a^k denotes the k-th iteration of a
(offset 1). The entry (Rémy Sigrist, Apr 2017) conjectures a(n) ~ 2n.

Conventions: sequences are functions ℕ → ℕ indexed from 1 (the value at 0 is irrelevant and never
reached by iteration from a positive index, since all terms are positive). A sequence is admissible
if its terms at positive indices are positive and distinct and all iterates of every positive n are
pairwise coprime. We characterize A285848 literally as the lexicographically least admissible
sequence (comparing values at indices 1, 2, 3, ...), and state the claim for every such a.
-/

namespace OMA.S_oeis_a285848

/-- Admissible sequences: positive, distinct terms (at positive indices), and pairwise coprime
iterates a^i(n), a^j(n) for i > j >= 0 and n > 0. -/
def Admissible (b : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → 0 < b n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → b m = b n → m = n) ∧
    ∀ n : ℕ, 0 < n → ∀ i j : ℕ, j < i → Nat.Coprime (b^[i] n) (b^[j] n)

/-- A285848 characterized as the lexicographically earliest admissible sequence. -/
def IsA285848 (a : ℕ → ℕ) : Prop :=
  Admissible a ∧
    ∀ b : ℕ → ℕ, Admissible b → (∃ n : ℕ, 0 < n ∧ b n ≠ a n) →
      ∃ n : ℕ, 0 < n ∧ (∀ k : ℕ, 0 < k → k < n → a k = b k) ∧ a n < b n

theorem main :
    ∀ a : ℕ → ℕ, IsA285848 a →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => 2 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a285848
