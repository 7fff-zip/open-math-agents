import Mathlib

/-!
# OEIS A374057: k whose primitive practical numbers in [k/2, k) all have primitive practical complements

Source: https://oeis.org/A374057
Credit: Sudharsan Rajendiran

A374057 lists the integers `k` such that all `k - p` are primitive practical numbers, where `p` runs
over the primitive practical numbers (A267124) in the range `k/2 ≤ p < k`. The OEIS entry conjectures
that the sequence is finite and full, i.e. that its terms are exactly the listed
`2, 3, 4, 7, 8, 12, 21, 22, 26, 62, 72, 182`.

Conventions: `n` is practical if `n > 0` and every `m ≤ n` is a sum of distinct divisors of `n`. A
practical number is primitive if dividing it by any prime whose square divides it gives a number that
is not practical (this includes all squarefree practical numbers). As in the OEIS program, `k` is
required to have at least one primitive practical `p` with `k/2 ≤ p < k` (written `k ≤ 2p`).
-/

namespace OMA.S_oeis_a374057

/-- `n` is a practical number. -/
def Practical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ≤ n, ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m

/-- `n` is a primitive practical number (A267124). -/
def PrimPractical (n : ℕ) : Prop :=
  Practical n ∧ ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → ¬ Practical (n / p)

/-- `k` is a term of A374057. -/
def IsTerm (k : ℕ) : Prop :=
  (∃ p, PrimPractical p ∧ k ≤ 2 * p ∧ p < k) ∧
    ∀ p, PrimPractical p → k ≤ 2 * p → p < k → PrimPractical (k - p)

/-- Conjecture: A374057 is finite and consists exactly of the listed terms. -/
theorem main : {k : ℕ | IsTerm k} = {2, 3, 4, 7, 8, 12, 21, 22, 26, 62, 72, 182} := by
  sorry

end OMA.S_oeis_a374057
