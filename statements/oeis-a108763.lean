import Mathlib
/-
# A108763: rotating prime residues modulo 8

Source: https://oeis.org/A108763

The sequence sends a prime congruent to `1`, `3`, `5`, `7` modulo `8`
to the next residue class modulo `8`: `8m+1`, `8m+3`, `8m+5`,
`8m+7` map to `8m+3`, `8m+5`, `8m+7`, `8m+1` respectively.  The entry
conjectures that for every whole number `k` some term of the sequence
has exactly `k` prime factors, counted with multiplicity.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that conjecture over all `k`, including `k = 0` (the term
`1` occurs).  An independent computation reproduced all `999`
published terms exactly, and every value `k` from `0` to `13` occurs
already among the first `500000` terms.  The body remains `sorry`
pending human review.
-/
namespace OMA.S_oeis_a108763

/-- The `n`-th prime number (so `nthPrime 1 = 2`). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The rotation of the odd residue classes modulo `8`. -/
def rot8 (p : ℕ) : ℕ := if p % 8 = 7 then p - 6 else p + 2

/-- Number of prime factors of `n`, counted with multiplicity. -/
def primeFactorCount (n : ℕ) : ℕ := (Nat.primeFactorsList n).length

/-- Conjecture: every natural number occurs as the number of prime
factors of some term of the sequence. -/
theorem main :
    ∀ k : ℕ, ∃ n : ℕ, 1 < n ∧
      primeFactorCount (rot8 (nthPrime n)) = k := by
  sorry

end OMA.S_oeis_a108763
