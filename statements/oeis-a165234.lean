import Mathlib

/-!
# OEIS A165234: least prime p with 2x^2 + p prime for x = 0..n-1 and composite for x = n

Source: https://oeis.org/A165234
Credit: Sudharsan Rajendiran

A165234(n) (offset 1) is the least prime `p` such that `2x^2 + p` is prime for `x = 0..n-1` and
composite for `x = n`. The entry states that, assuming the prime k-tuples conjecture, this sequence
is defined for every `n > 0`, i.e. such a prime `p` exists for every `n >= 1`.

Conventions: we state this conditional claim. The prime k-tuples conjecture is stated in its
standard form for shifts: for every finite set `h` of natural numbers that is admissible (for every
prime `q` some residue `r` makes all `r + x`, `x ∈ h`, prime to `q`), there are infinitely many `p`
with all `p + x`, `x ∈ h`, prime. Since `p + 2n^2 >= 2`, composite is the same as not prime.
-/

namespace OMA.S_oeis_a165234

/-- The prime k-tuples conjecture (Dickson's conjecture for shifts). -/
def PrimeTuples : Prop :=
  ∀ h : Finset ℕ, (∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ x ∈ h, ¬ q ∣ r + x) →
    Set.Infinite {p : ℕ | ∀ x ∈ h, (p + x).Prime}

/-- `p` is a valid candidate for index `n`: `p` is prime, `2x^2 + p` is prime for `x < n`, and
`2n^2 + p` is composite. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ (∀ x < n, (2 * x ^ 2 + p).Prime) ∧ ¬ (2 * n ^ 2 + p).Prime

theorem main : PrimeTuples → ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, Good n p := by
  sorry

end OMA.S_oeis_a165234
