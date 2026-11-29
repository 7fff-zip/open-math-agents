import Mathlib

/-!
# OEIS A057652: n such that n - 2^k is a lucky number for all 1 < 2^k < n

Source: https://oeis.org/A057652
Credit: Sudharsan Rajendiran

A057652 lists the numbers `n` such that `n - 2^k` is a lucky number (A000959) for all `k` with
`1 < 2^k < n`; the known terms are `1, 2, 3, 5, 11, 17, 647`. M. F. Hasler (Oct 15 2010) notes that
one can conjecture finiteness of this sequence, as Erdős did for A039669. We state this conjecture:
the set of such `n` is finite.

Conventions: lucky numbers are defined by the sieve of A000959: start with the odd numbers
`1, 3, 5, ...`; for `j = 2, 3, ...`, if the `j`-th surviving number is `k`, delete every `k`-th
surviving number (positions counted from 1). Deleting positions is stable under taking prefixes, so
`x` is lucky iff it survives the sieve run on the odd numbers `≤ x`; the sieve runs with fuel `x`,
which suffices since the index `j` increases at each step and the list has at most `x` elements.
We checked that this reproduces A000959 and the listed terms of A057652 below 6000.
-/

namespace OMA.S_oeis_a057652

/-- Delete the elements of `l` whose position (counted from `i`) is divisible by `k`. -/
def dropEvery (k : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, x :: xs => if i % k = 0 then dropEvery k (i + 1) xs else x :: dropEvery k (i + 1) xs

/-- The lucky sieve with fuel: at index `j` (0-based), the surviving element `k` at that index
removes every `k`-th element (1-based positions). -/
def luckySieve : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, l => l
  | f + 1, j, l =>
    match l[j]? with
    | none => l
    | some k => luckySieve f (j + 1) (dropEvery k 1 l)

/-- A000959 membership: `x` is a lucky number. -/
def IsLucky (x : ℕ) : Prop :=
  x ∈ luckySieve x 1 ((List.range ((x + 1) / 2)).map fun i => 2 * i + 1)

/-- The terms of A057652. -/
def S : Set ℕ := {n | ∀ k : ℕ, 1 < 2 ^ k → 2 ^ k < n → IsLucky (n - 2 ^ k)}

theorem main : S.Finite := by
  sorry

end OMA.S_oeis_a057652
