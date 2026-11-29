import Mathlib

/-!
# OEIS A372697: A280866 is a permutation (no zeros in A372697)

Source: https://oeis.org/A372697

Credit: @max-otc

Claim: every squarefree number A019565(n) (n ≥ 0) appears in A280866, where A280866 is the
lexicographically earliest sequence of distinct positive integers such that every maximal run
of consecutive multiples of a prime p has length at least 2.
Conventions: A280866 is indexed from 0 here (shifted from the OEIS offset 1) and is
characterised as the lexicographically least valid sequence. The statement is for any such
least sequence.
Not stated here: the equivalence with A280866 being a permutation of the naturals.
-/

namespace OMA.S_oeis_a372697

/-- A019565: product of `prime (k+1)` over the set bits `k` of `n`. -/
noncomputable def A019565 (n : ℕ) : ℕ :=
  ∏ k ∈ (Finset.range (n + 1)).filter (fun k => n.testBit k = true), Nat.nth Nat.Prime k

/-- Validity: positive, distinct terms; each maximal run of multiples of a prime has length ≥ 2. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ Function.Injective a ∧
  ∀ p, p.Prime → ∀ i, p ∣ a i → (i = 0 ∨ ¬ p ∣ a (i - 1)) → p ∣ a (i + 1)

/-- Lexicographically least valid sequence. -/
def LexLeast (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ¬ ∃ b, Valid b ∧ ∃ n, (∀ i < n, b i = a i) ∧ b n < a n

theorem main : ∀ a : ℕ → ℕ, LexLeast a → ∀ n : ℕ, ∃ k, a k = A019565 n := by
  sorry

end OMA.S_oeis_a372697
