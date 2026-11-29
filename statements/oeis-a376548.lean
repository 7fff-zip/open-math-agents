import Mathlib

/-!
# OEIS A376548: Least novel multiple of sopfr or of the least prime factor

Source: https://oeis.org/A376548
Credit: Sudharsan Rajendiran

A376548 (offset 1): `a(1) = 1`, `a(2) = 2`. For `n > 2`, with `j = a(n-1)` and `p` the smallest prime
factor of `j`, `a(n)` is the smallest novel multiple of `sopfr(j)` (the sum of the prime factors of
`j` with multiplicity) if `j` is in A046363 (composite numbers whose sopfr is prime), or of `p` if it
is not. The entry conjectures that it is a permutation of the positive integers; we state this as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

Conventions: novel means not among the earlier terms; multiples are positive. `tab N` is the list of
the first `N` terms. The definition reproduces all listed data of A376548 (checked numerically).
-/

namespace OMA.S_oeis_a376548

/-- `sopfr(j)`: the sum of the prime factors of `j` with multiplicity. -/
def sopfr (j : ℕ) : ℕ := ∑ p ∈ j.primeFactors, p * j.factorization p

/-- `j` is in A046363: composite with `sopfr(j)` prime. -/
abbrev InA046363 (j : ℕ) : Prop := 1 < j ∧ ¬ j.Prime ∧ (sopfr j).Prime

/-- The least positive multiple of `d` not in the list `l`. -/
noncomputable def novel (l : List ℕ) (d : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ d ∣ m ∧ m ∉ l}

/-- The next term after the list `l` of terms so far. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 2 then l.length + 1
  else
    let j := l.getD (l.length - 1) 0
    if InA046363 j then novel l (sopfr j) else novel l j.minFac

/-- The list of the first `N` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [next (tab N)]

/-- A376548(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a376548
