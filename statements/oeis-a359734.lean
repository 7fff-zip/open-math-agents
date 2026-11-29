import Mathlib

/-!
# OEIS A359734: lexicographically earliest sequence with the same digits as its distances to the nearest prime

Source: https://oeis.org/A359734
Credit: Sudharsan Rajendiran

A359734 is the lexicographically earliest sequence of distinct nonnegative integers `a(0), a(1), ...`
such that the sequence `A051699(a(n))` (distance from `a(n)` to the nearest prime) has the same
sequence of digits, i.e. the concatenation of the decimal expansions of the terms `a(n)` equals the
concatenation of the decimal expansions of the terms `A051699(a(n))`. It is conjectured (OEIS entry)
that the sequence is a permutation of the nonnegative integers.

Conventions: offset 0. `dig m` is the list of decimal digits of `m`, most significant first, with
`dig 0 = [0]`. `dist m` is the least `k` such that `m + k` or `m - k` (with `k ≤ m`) is prime, so
`dist 0 = 2`. The sequence is built greedily as in the OEIS entry: given the first `n` terms, `a(n)`
is the least unused `m` such that the digit string of the terms so far (with `m` appended) and the
digit string of their distances remain consistent (one is a prefix of the other). The conjecture is
stated as surjectivity of `a` (injectivity holds by construction).
-/

namespace OMA.S_oeis_a359734

/-- Decimal digits of `m`, most significant first, with `dig 0 = [0]`. -/
def dig (m : ℕ) : List ℕ :=
  if m = 0 then [0] else (Nat.digits 10 m).reverse

/-- A051699(m): the distance from `m` to the nearest prime. -/
noncomputable def dist (m : ℕ) : ℕ :=
  sInf {k : ℕ | (m + k).Prime ∨ (k ≤ m ∧ (m - k).Prime)}

/-- Concatenation of the decimal digit lists of the entries of `L`. -/
def concatDigits (L : List ℕ) : List ℕ :=
  L.flatMap dig

/-- Two digit strings are consistent if one is a prefix of the other. -/
def Consistent (u v : List ℕ) : Prop :=
  u <+: v ∨ v <+: u

/-- The first `n` terms of A359734, built greedily. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m : ℕ | m ∉ L ∧
      Consistent (concatDigits (L ++ [m])) (concatDigits ((L ++ [m]).map dist))}]

/-- A359734(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms (n + 1)).getLastD 0

/-- Conjecture: A359734 is a permutation of the nonnegative integers (every `m` occurs). -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a359734
