import Mathlib

/-!
# OEIS A222296: Fibonacci numbers with exactly n 1's in binary

Source: https://oeis.org/A222296
Credit: Sudharsan Rajendiran

Row `n` of the irregular triangle A222296 lists the Fibonacci numbers whose binary representation
has exactly `n` ones. The example section (T. D. Noe) records the conjecture that row `3` is
complete, i.e. equal to `{13, 21}`, and that the subsequent rows `4, ..., 13` are
`{89, 610, 2584}`, `{55, 233, 4181}`, `{377, 10946, 46368, 75025}`, `{1597}`,
`{987, 6765, 17711, 832040}`, `{121393, 2178309}`, `{39088169}`,
`{28657, 196418, 317811, 1346269, 9227465}`, `{514229, 5702887, 14930352, 63245986, 4807526976}`,
`{3524578, 2971215073}`. We state these eleven set equalities as a conjunction.

Conventions: Fibonacci numbers are the values `Nat.fib k`, `k ≥ 0`; the number of ones in the
binary representation of `m` is the sum of the base-2 digits `(Nat.digits 2 m).sum`. Rows are
sets of values (the repeated value `1 = F(1) = F(2)` does not matter here).
-/

namespace OMA.S_oeis_a222296

/-- Row `n`: the set of Fibonacci numbers with exactly `n` ones in binary. -/
def row (n : ℕ) : Set ℕ := {m | (∃ k, Nat.fib k = m) ∧ (Nat.digits 2 m).sum = n}

theorem main :
    row 3 = {13, 21} ∧
    row 4 = {89, 610, 2584} ∧
    row 5 = {55, 233, 4181} ∧
    row 6 = {377, 10946, 46368, 75025} ∧
    row 7 = {1597} ∧
    row 8 = {987, 6765, 17711, 832040} ∧
    row 9 = {121393, 2178309} ∧
    row 10 = {39088169} ∧
    row 11 = {28657, 196418, 317811, 1346269, 9227465} ∧
    row 12 = {514229, 5702887, 14930352, 63245986, 4807526976} ∧
    row 13 = {3524578, 2971215073} := by
  sorry

end OMA.S_oeis_a222296
