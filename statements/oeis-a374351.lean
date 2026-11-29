import Mathlib

/-!
# OEIS A374351: lexicographically earliest sequence with primorial radical condition on triples

Source: https://oeis.org/A374351
Credit: @max-otc

Claim: the sequence a(1), a(2), ... is a permutation of the positive integers. The sequence is the greedy one from the OEIS comment: a(n) is the least unused k with gcd(k, a(n-2)) = 1 and rad(a(n-2)*a(n-1)*k) a primorial number.
Conventions: offset 1; the seeds a(1)=1, a(2)=2 are fixed, and greedy applies from n = 3. The `st` list holds terms most recent first.
Not stated here: the conjecture about primes p > 2 (least unused odd term, 2 | i, rad(i*j) primorial), since its wording is ambiguous.
-/

namespace OMA.S_oeis_a374351

/-- Radical: product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A primorial number: product of the first m primes (including 1 for m = 0). -/
def IsPrimorialNum (x : ℕ) : Prop := ∃ m : ℕ, primorial m = x

/-- Greedy next term given the history (most recent first). -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getD 1 0) ∧
    IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * k))}

/-- State after n steps: list of terms, most recent first, of length n + 2. -/
noncomputable def st : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => nextTerm (st n) :: st n

/-- The sequence a(n) for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (st n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a374351
