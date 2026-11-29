import Mathlib

/-!
# A365009: semiprimes that are the concatenation of two or more semiprimes

Source: https://oeis.org/A365009

Credit: @max-otc

Claim: the fraction of semiprimes ≤ N that lie in A365009 tends to 1 as N → ∞.
Conventions: a semiprime is a natural number n with Ω(n) = 2. Concatenation is in base 10, with each piece written without leading zeros. A list of k ≥ 2 semiprimes is read in written order, which is why the digit lists are reversed in the definition.
Not stated here: the question 'What is the first N for which that fraction ≥ 1/2?'.
-/

namespace OMA.S_oeis_a365009

open ArithmeticFunction

/-- `n` is a semiprime: it has exactly two prime factors counted with multiplicity. -/
def IsSemiprime (n : ℕ) : Prop := ArithmeticFunction.cardFactors n = 2

/-- `n` is a semiprime that is the base-10 concatenation of two or more semiprimes.
The list `l` is in written order, so the little-endian digit lists are concatenated in reverse order. -/
def InA365009 (n : ℕ) : Prop :=
  IsSemiprime n ∧ ∃ l : List ℕ, 2 ≤ l.length ∧ (∀ x ∈ l, IsSemiprime x) ∧
    n = Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))

open Classical in
/-- Number of semiprimes `≤ N`. -/
noncomputable def semiprimeCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter IsSemiprime).card

open Classical in
/-- Number of terms of A365009 that are `≤ N`. -/
noncomputable def seqCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter InA365009).card

theorem main : Filter.Tendsto
    (fun N : ℕ => (seqCount N : ℝ) / (semiprimeCount N : ℝ))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a365009
