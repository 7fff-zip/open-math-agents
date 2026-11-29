import Mathlib

/-!
# OEIS A215343: Poulet numbers of the form 2p^2 - p with p a Poulet number

Source: https://oeis.org/A215343
Credit: Sudharsan Rajendiran

A215343 lists the Fermat pseudoprimes to base 2 (Poulet numbers, A001567) that can be written as
`2*p^2 - p` with `p` also a Poulet number. The entry generalizes to `(n+1)*p^2 - n*p` with `n >= 1`
and states two conjectures: (1) there are infinitely many Poulet numbers that can be written as
`(n+1)*p^2 - n*p` with `n >= 1` and `p` another Poulet number; (2) for any Poulet number `p`, there
are infinitely many Poulet numbers that can be written as `(n+1)*p^2 - n*p` with `n >= 1`.
We state both, as a conjunction.

Conventions: a Poulet number is `Nat.FermatPsp m 2` (composite `m > 1` with `m ∣ 2^(m-1) - 1`).
Natural subtraction is harmless since `(n+1)*p^2 >= n*p`.
-/

namespace OMA.S_oeis_a215343

/-- Poulet number: a Fermat pseudoprime to base 2. -/
def Poulet (m : ℕ) : Prop := Nat.FermatPsp m 2

theorem main :
    Set.Infinite {m : ℕ | Poulet m ∧ ∃ n p : ℕ, 1 ≤ n ∧ Poulet p ∧ m = (n + 1) * p ^ 2 - n * p} ∧
      ∀ p : ℕ, Poulet p →
        Set.Infinite {m : ℕ | Poulet m ∧ ∃ n : ℕ, 1 ≤ n ∧ m = (n + 1) * p ^ 2 - n * p} := by
  sorry

end OMA.S_oeis_a215343
