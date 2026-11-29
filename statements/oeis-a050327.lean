import Mathlib

/-!
# OEIS A050327: factorizations into distinct squarefree factors, indexed by prime signatures

Source: https://oeis.org/A050327
Credit: Sudharsan Rajendiran

A050327(n) = A050326(A025487(n)), where A050326(m) is the number of factorizations of `m` into
distinct squarefree numbers `> 1` and A025487 lists, in increasing order, the products of primorials
(the least integer of each prime signature). Michael De Vlieger (Oct 06 2017) conjectured that the
prime signatures corresponding to the primorials A002110(i) with `i > 1` set records in this
sequence. We state: for every `i ≥ 2`, A050326 of the `i`-th primorial is strictly larger than
A050326 of every smaller term of A025487.

Conventions: a factorization into distinct squarefree factors `> 1` is a finite set `S` of such
numbers with product `m` (for `m = 1` the empty set, so A050326(1) = 1). Membership in A025487 is
`0 < m` together with nonincreasing exponents along the primes `p_0 = 2, p_1 = 3, ...`. The `i`-th
primorial is the product of the first `i` primes. The definitions reproduce the listed data of
A050326 and A050327, and the conjecture holds for `2 ≤ i ≤ 6` (checked numerically).
-/

namespace OMA.S_oeis_a050327

/-- A050326(m): the number of factorizations of `m` into distinct squarefree numbers `> 1`. -/
def f (m : ℕ) : ℕ :=
  ((m.divisors.filter fun d => 1 < d ∧ Squarefree d).powerset.filter
    fun S => ∏ d ∈ S, d = m).card

/-- `m` is a term of A025487: a product of primorials, i.e. `m > 0` with nonincreasing prime
exponents along consecutive primes. -/
def IsA025487 (m : ℕ) : Prop :=
  0 < m ∧ ∀ i : ℕ,
    m.factorization (Nat.nth Nat.Prime (i + 1)) ≤ m.factorization (Nat.nth Nat.Prime i)

/-- The `i`-th primorial A002110(i), the product of the first `i` primes. -/
noncomputable def primorial' (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

theorem main :
    ∀ i : ℕ, 2 ≤ i → ∀ m : ℕ, IsA025487 m → m < primorial' i → f m < f (primorial' i) := by
  sorry

end OMA.S_oeis_a050327
