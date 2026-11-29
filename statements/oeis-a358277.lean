import Mathlib

/-!
# OEIS A358277: least unused number coprime to the previous Omega(a(n-1)) terms

Source: https://oeis.org/A358277
Credit: @xor2k

A358277: `a(1) = 1, a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not occurring
earlier such that `a(n)` is coprime to the previous `Omega(a(n-1))` terms. The OEIS entry
(Scott R. Shannon, Nov 08 2022) states: The sequence is conjectured to be a permutation of the
positive integers. (The fixed points found in the first 100000 terms and the remark on three
straight lines are computational observations and are not stated.)

Conventions: `Omega` is the number of prime factors counted with multiplicity
(`ArithmeticFunction.cardFactors`). `terms k` is the list of the first `k + 2` terms, newest first,
so the previous `w` terms are `List.take w` of it (the list always has more than
`Omega(a(n-1))` entries, checked numerically for 3000 terms). `a n` (offset 1) reads term `n` from
it. The permutation conjecture is `Set.BijOn a` from the indices `n ≥ 1` onto the positive
integers. Compared with DATA: identical for all 76 listed terms (computed in python from this
definition).
-/

namespace OMA.S_oeis_a358277

/-- The next term after the terms `L` (newest first): the least positive `m` not in `L` that is
coprime to each of the newest `Omega(L[0])` entries of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    ∀ y ∈ L.take (ArithmeticFunction.cardFactors (L.getD 0 0)), Nat.Coprime m y}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358277(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a358277
