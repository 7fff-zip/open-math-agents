import Mathlib

/-!
# OEIS A256461: first prime partial sum of the Yellowstone permutation starting at n

Source: https://oeis.org/A256461
Credit: Sudharsan Rajendiran

A256461(n) (offset 1) is the smallest `k ≥ 0` such that `Y(n) + Y(n+1) + ... + Y(n+k)` is prime, or
-1 if there is no such `k`, where `Y` = A098550 is the Yellowstone permutation: `Y(n) = n` for
`n ≤ 3`, otherwise the smallest number not occurring earlier having at least one common factor with
`Y(n-2)` but none with `Y(n-1)`. The entry conjectures that `a(n) ≥ 0` for all `n`, i.e. for every
`n ≥ 1` some sum `Y(n) + ... + Y(n+k)` with `k ≥ 0` is prime. We state this.

Conventions: `Y` is built greedily as a list `[1, 2, 3, ...]` in index order (offset 1), as in the
template for A256368.
-/

namespace OMA.S_oeis_a256461

/-- The next term of the Yellowstone sequence after the prefix `L` (in index order). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
    1 < Nat.gcd (L.dropLast.getLastD 0) m}

/-- The first `k + 3` terms of the Yellowstone permutation. -/
noncomputable def yList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => yList k ++ [next (yList k)]

/-- A098550(n), offset 1. -/
noncomputable def Y (n : ℕ) : ℕ := (yList n).getD (n - 1) 0

/-- Conjecture: `A256461(n) ≥ 0` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (∑ i ∈ Finset.range (k + 1), Y (n + i)).Prime := by
  sorry

end OMA.S_oeis_a256461
