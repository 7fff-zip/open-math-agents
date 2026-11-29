import Mathlib

/-!
# OEIS A124900: largest order of a solvable transitive group of degree n

Source: https://oeis.org/A124900
Credit: @max-otc

Claim (Jasinski's conjecture): a(prime(n)) is unbounded, and a(p) = p(p-1) for every prime p.
Conventions: a(n) is the largest cardinality of a solvable subgroup of Perm (Fin n) acting transitively on Fin n
(these are the possible solvable transitive Galois groups). The unboundedness is stated along Nat.nth Nat.Prime n,
which enumerates the primes from 2 (index 0).
Not stated here: the 'appears'/'may' hedging; only the precise equality and unboundedness are stated.
-/

namespace OMA.S_oeis_a124900

/-- Largest order of a solvable transitive subgroup of the symmetric group on `n` points. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup (Equiv.Perm (Fin n)),
    IsSolvable H ∧ MulAction.IsPretransitive H (Fin n) ∧ Nat.card H = k}

theorem main :
    (∀ p : ℕ, p.Prime → a p = p * (p - 1)) ∧
    Filter.Tendsto (fun n => a (Nat.nth Nat.Prime n)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a124900
