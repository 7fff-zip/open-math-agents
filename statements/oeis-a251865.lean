import Mathlib

/-!
# OEIS A251865: maximal-order elements modulo n

Source: https://oeis.org/A251865
Credit: Sudharsan Rajendiran

A251865 is the irregular triangle whose row `n` (n ≥ 1) lists the residues `0 ≤ m < n` coprime to
`n` whose multiplicative order modulo `n` is maximal, i.e. equals the Carmichael function
`λ(n)` (A002322). Eric Chen conjectured (May 2015) that the triangle contains every nonsquare
number infinitely many times. We state: for every nonsquare natural number `m`, the set of rows
`n` that contain `m` is infinite.

Conventions: `m` lies in row `n` iff `m < n`, `Nat.Coprime m n` and
`orderOf (m : ZMod n) = Monoid.exponent (ZMod n)ˣ` (the exponent of the unit group, which is the
maximal order of a unit, i.e. `λ(n)`). Row 1 is `0`, as in the entry. Nonsquare means
`¬ IsSquare m`; since the triangle lists each element at most once per row, occurring infinitely
many times is the same as occurring in infinitely many rows.
-/

namespace OMA.S_oeis_a251865

/-- `m` occurs in row `n` of A251865: a residue below `n`, coprime to `n`, of maximal order. -/
def InRow (n m : ℕ) : Prop :=
  m < n ∧ Nat.Coprime m n ∧ orderOf (m : ZMod n) = Monoid.exponent (ZMod n)ˣ

theorem main : ∀ m : ℕ, ¬ IsSquare m → Set.Infinite {n : ℕ | 1 ≤ n ∧ InRow n m} := by
  sorry

end OMA.S_oeis_a251865
