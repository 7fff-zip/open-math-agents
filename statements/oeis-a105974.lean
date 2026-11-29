import Mathlib.Data.Nat.Totient
import Mathlib.Order.Defs.Unbundled
import Mathlib.SetTheory.Cardinal.Finite

/-!
# OEIS A105974: (A001035(n) - 1)/2, posets on n labeled elements, eventually periodic modulo m

Source: https://oeis.org/A105974

A105974 (offset 0): "(A001035(n) - 1)/2 where A001035 is the number of partially ordered sets
("posets") with n labeled elements." Comment in the entry: "Conjectures: a(n) is (pre)periodic
modulo m for all m, the lengths of the ending periods being given by 2*A000010(m) if m is a power
of 2 and A000010(m) otherwise. A000010 is Euler's totient function."

Conventions.
- A001035(n) (offset 0, terms 1, 1, 3, 19, 219, 4231, ...) is the number of partial orders on an
  `n`-element labeled set: relations `r` on `Fin n` that are reflexive, transitive and
  antisymmetric (`IsPartialOrder (Fin n) r`). Relations are `Prop`-valued, so two relations are
  equal exactly when they relate the same pairs. A001035(n) is odd (reversing a partial order is
  an involution whose only fixed point is the equality relation), so `a n` below is the exact
  quotient (A001035(n) - 1)/2.
- `periodLength m` is 2 * totient m when m is a power of 2 and totient m otherwise. The case
  m = 1 = 2^0 is harmless, since every congruence modulo 1 holds.
- "(pre)periodic modulo m with ending period of length L" is stated as: there is `N` such that
  a(n + L) ≡ a(n) (mod m) for every n ≥ N. The length L is read as a period of the tail, not
  necessarily the least one: the known terms already show a smaller least period for some m
  (for m = 2 every known a(n) with n ≥ 2 is odd, so the least period is 1, not 2; for m = 15, 20
  and 21 it is half of the stated length). A pre-period is needed: the congruence fails for some
  n ≤ 3 (for example m = 8, n = 3).
- The conjecture is stated for all m ≥ 1; m = 0 (exact equality) is excluded, as a(n) grows.

Data check. The brute-force count of partial orders on `Fin n` gives 1, 1, 3, 19, 219 for
n = 0, ..., 4, matching A001035. With A001035(0..19) from the b-file of A001035, the congruence
a(n + periodLength m) ≡ a(n) (mod m) holds in all 216 cases with 1 ≤ m ≤ 40, 4 ≤ n and
n + periodLength m ≤ 19.
-/

namespace OMA.S_oeis_a105974

/-- A001035(n): the number of partial orders on the labeled set `Fin n`. -/
noncomputable def numPosets (n : ℕ) : ℕ :=
  Nat.card {r : Fin n → Fin n → Prop // IsPartialOrder (Fin n) r}

/-- A105974(n) = (A001035(n) - 1) / 2. -/
noncomputable def a (n : ℕ) : ℕ := (numPosets n - 1) / 2

open Classical in
/-- The conjectured length of the ending period modulo `m`: 2 * totient m if `m` is a power of 2,
and totient m otherwise. -/
noncomputable def periodLength (m : ℕ) : ℕ :=
  if ∃ k : ℕ, m = 2 ^ k then 2 * Nat.totient m else Nat.totient m

/-- For every modulus `m ≥ 1`, the sequence `a n` modulo `m` is eventually periodic with period
`periodLength m`. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    a (n + periodLength m) ≡ a n [MOD m] := by
  sorry

end OMA.S_oeis_a105974
