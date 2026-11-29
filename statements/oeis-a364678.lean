import Mathlib

/-!
# OEIS A364678: maximum number of primes between consecutive multiples of n permitted by divisibility

Source: https://oeis.org/A364678
Credit: Sudharsan Rajendiran

A364678(n) (offset 1) is the maximum number of primes between consecutive multiples of n, as
permitted by divisibility considerations; equivalently (per the OEIS entry), the maximum size of an
admissible tuple strictly contained in (0, n) all of whose elements are relatively prime to n.
A tuple is admissible if for every prime p some residue class modulo p contains none of its elements.
The OEIS entry states two conjectures:
Conjecture 1: every nonnegative integer appears in the sequence.
Conjecture 2: for every n, there are infinitely many k such that there are exactly a(n) primes
strictly between n*k and n*(k+1).

Conventions: tuples are finite sets `S ⊆ Finset.Ioo 0 n`; admissibility is
`∀ p prime, ∃ r < p, ∀ x ∈ S, x % p ≠ r`; a(n) is the supremum of the sizes of such sets with all
elements coprime to n (the set of sizes is finite and contains 0). In Conjecture 2, k ranges over ℕ.
-/

namespace OMA.S_oeis_a364678

/-- A finite set of naturals is admissible if it misses some residue class modulo every prime. -/
def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ S, x % p ≠ r

/-- A364678(n): the largest size of an admissible set inside (0, n) of residues coprime to n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Ioo 0 n ∧ (∀ x ∈ S, Nat.Coprime x n) ∧
    Admissible S ∧ S.card = k}

theorem main :
    (∀ m : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      (∀ n : ℕ, 1 ≤ n →
        {k : ℕ | ((Finset.Ioo (n * k) (n * (k + 1))).filter Nat.Prime).card = a n}.Infinite) := by
  sorry

end OMA.S_oeis_a364678
