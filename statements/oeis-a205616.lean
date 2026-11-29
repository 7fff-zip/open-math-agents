import Mathlib

/-!
# OEIS A205616: even numbers that are not the sum of two non-Ramanujan primes

Source: https://oeis.org/A205616
Credit: Sudharsan Rajendiran

A205616 lists the (positive) even numbers that are not the sum of two non-Ramanujan primes
(A174635: primes that are not Ramanujan primes A104272). The data are
`2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628`; the entry notes there are no
other terms below `2*10^8` and that the list is conjectured to be complete. We state that the set of
such even numbers equals this finite set.

Conventions: `π = Nat.primeCounting`. The `n`-th Ramanujan prime `R_n` (`n ≥ 1`) is the least
`R` such that `π(x) - π(x/2) ≥ n` for all `x ≥ R`; since `π(x) - π(x/2)` only changes at
integers, it suffices to quantify over natural `x` with `x / 2` the floor quotient. A prime is
Ramanujan if it is the least element of this set for some `n ≥ 1` (`IsLeast`). The two summands
may be equal.
-/

namespace OMA.S_oeis_a205616

/-- `p` is a Ramanujan prime: `p = R_n` for some `n ≥ 1`, where `R_n` is the least `R` with
`π(x) - π(x/2) ≥ n` for all `x ≥ R`. -/
def IsRamanujan (p : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧
    IsLeast {R : ℕ | ∀ x : ℕ, R ≤ x → n ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)} p

/-- A174635: primes that are not Ramanujan primes. -/
def IsNonRamanujanPrime (p : ℕ) : Prop := p.Prime ∧ ¬ IsRamanujan p

theorem main :
    {m : ℕ | 0 < m ∧ Even m ∧
        ¬ ∃ p q : ℕ, IsNonRamanujanPrime p ∧ IsNonRamanujanPrime q ∧ p + q = m} =
      ({2, 4, 52, 70, 100, 124, 130, 148, 208, 232, 238, 292, 352, 418, 628} : Set ℕ) := by
  sorry

end OMA.S_oeis_a205616
