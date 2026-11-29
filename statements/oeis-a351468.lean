import Mathlib

/-!
# Newey's permutation-containing sequences are not always shortest (A351468)

Source: https://oeis.org/A351468

Credit: @max-otc

Claim: for n = 3..7 the minimal length of a sequence over {1..n} containing every permutation of 1..n as a subsequence equals n^2 - 2n + 4 (the length of Newey's row n). For every n ≥ 10 there is a shorter such sequence, with length below n^2 - 2n + 4.
Conventions: sequences are lists of naturals with all terms in 1..n; subsequence means List.Sublist (not necessarily consecutive).
Not stated here: the 'obvious conjecture' that Newey's rows are always shortest (the source says it is false), and the specific n = 16 example (implied by the n ≥ 10 claim).
-/

namespace OMA.S_oeis_a351468

/-- `s` has all terms in `1..n` and contains every permutation of `1..n` as a subsequence. -/
def Good (n : ℕ) (s : List ℕ) : Prop :=
  (∀ x ∈ s, 1 ≤ x ∧ x ≤ n) ∧ ∀ σ : List ℕ, σ.Perm (List.range' 1 n) → σ.Sublist s

/-- For n = 3..7 the minimal length is n^2 - 2n + 4; for n ≥ 10 a shorter sequence exists. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → n ≤ 7 →
      (∃ s : List ℕ, Good n s ∧ s.length = n ^ 2 + 4 - 2 * n) ∧
      ∀ s : List ℕ, Good n s → n ^ 2 + 4 - 2 * n ≤ s.length) ∧
    (∀ n : ℕ, 10 ≤ n → ∃ s : List ℕ, Good n s ∧ s.length < n ^ 2 + 4 - 2 * n) := by
  sorry

end OMA.S_oeis_a351468
