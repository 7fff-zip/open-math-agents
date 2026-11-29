import Mathlib

/-!
# OEIS A097060: revrepfigits (reverse replicating Fibonacci-like digits)

Source: https://oeis.org/A097060
Credit: Sudharsan Rajendiran

A097060 lists the numbers `n` with `k` decimal digits whose reversal occurs in the sequence that
starts with the `k` digits of `n` (most significant first) and continues with each term being the
sum of the previous `k` terms. Numbers ending in zero are not permitted. The entry conjectures
that the sequence is infinite; we state this conjecture (the second, informal conjecture that
revrepfigits are rarer than repfigits is not stated).

Conventions: as the data (starting 12, 24, 36, ...) shows, one-digit numbers are not counted, so
we require `10 <= n` (then the reversal has at least two digits and cannot be one of the initial
digits). The generated sequence is produced by a sliding window: start with the digit list of `n`
and repeatedly replace `L` by `L.tail ++ [L.sum]`; the `m`-th term is the head of the window after
`m` steps. The reversal of `n` is `Nat.ofDigits 10 (Nat.digits 10 n).reverse`.
-/

namespace OMA.S_oeis_a097060

/-- One step of the Fibonacci-like window: drop the first term, append the sum. -/
def step (L : List ℕ) : List ℕ := L.tail ++ [L.sum]

/-- The `m`-th term of the sequence generated from the digits of `n` (most significant first). -/
def term (n m : ℕ) : ℕ := ((step^[m]) (Nat.digits 10 n).reverse).headD 0

/-- The decimal reversal of `n`. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- `n` is a revrepfigit: at least two digits, not ending in zero, and its reversal occurs in
the generated sequence. -/
def IsRevrepfigit (n : ℕ) : Prop :=
  10 ≤ n ∧ n % 10 ≠ 0 ∧ ∃ m : ℕ, term n m = rev n

theorem main : Set.Infinite {n : ℕ | IsRevrepfigit n} := by
  sorry

end OMA.S_oeis_a097060
