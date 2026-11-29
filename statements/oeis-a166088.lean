import Mathlib

/-!
# OEIS A166088: odd k whose Jacobi-symbol partial sums vanish exactly 8 times

Source: https://oeis.org/A166088
Credit: Sudharsan Rajendiran

A166088 lists the odd integers `k` for which `Sum_{i=1..u} J(i, k)` takes the value zero exactly 8
times as `u` ranges from 1 to `k`, where `J(i, k)` is the Jacobi symbol. The known terms are
`29, 37, 41, 65, 73, 97, 177, 193`, and Antti Karttunen conjectured (2009) that there are no more
terms after 193 (checked up to 800001).

Conventions: `k` ranges over the odd natural numbers; `J(i, k)` is `jacobiSym (i : ℤ) k`. Although
the name says `u` ranges up to `k`, the defining program of A166040 (whose value 8 selects the terms)
and the data count only `u` from 1 to `k - 1` (the full sum at `u = k` is 0 for every non-square `k`,
and including it would give 9 zeros for 29); we follow the program and data. The conjecture is stated as: the set of such `k` is exactly the listed eight numbers.
-/

namespace OMA.S_oeis_a166088

/-- The number of `u ∈ [1, k - 1]` with `Sum_{i=1..u} J(i, k) = 0`. -/
def zeroCount (k : ℕ) : ℕ :=
  ((Finset.Ico (1 : ℕ) k).filter fun u : ℕ => (∑ i ∈ Finset.Icc (1 : ℕ) u, jacobiSym (i : ℤ) k) = 0).card

theorem main :
    {k : ℕ | Odd k ∧ zeroCount k = 8} = ({29, 37, 41, 65, 73, 97, 177, 193} : Set ℕ) := by
  sorry

end OMA.S_oeis_a166088
