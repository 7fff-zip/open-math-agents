import Mathlib

/-!
# A299962: Square array T(n, k) read by antidiagonals upwards, n > 0 and k > 0: T(n, k) is the k-th positive number whose Collatz sequence contains n.

Source: https://oeis.org/A299962
Credit: @sobrien032

The board excerpt gives the heading of this conditional block. The two conclusions are
the immediately following formula lines in A299962, revision #12:

"If the Collatz conjecture is true, then:
- T(1, k) = k for any k > 0,
- T(2, k) = k+1 for any k > 0."

A Collatz step sends an even number to its half and an odd number to three times the
number plus one. The Collatz conjecture says that every positive start reaches 1 after
some finite number of steps, possibly zero.

The comment referring to A070165 and the examples specify the trajectory convention.
The starting value counts as step zero, and the sequence includes the first 1 and stops
there. A start that never reaches 1 contributes every value it visits. In particular,
the trajectory from 1 consists only of 1, and the second row starts at 2.

For each row n > 0, list in increasing order the positive starts whose trajectories
contain n, counting each start once. This list is infinite: for every j ≥ 0 the start
`2^j * n` reaches n by j halvings before or at its first 1. The column k > 0 is
one-based, so `Nat.nth` uses index `k - 1`. The flattened offset is 1,2: the first
term is T(1,1), and the second term T(2,1) is the first that exceeds 1. Upward
antidiagonals have increasing n + k and decreasing n within each diagonal. The
formulas refer directly to the array coordinates.

The example tentatively compares row 1 to A000027. The conditional block states that
identity under the Collatz hypothesis. The separate formulas T(n,1) = A070167(n)
and T(3*n,k) = 3*n * 2^(k-1) lie outside the conditional block.
-/

namespace OMA.S_oeis_a299962

/-- The ordinary Collatz map on natural numbers. -/
def collatzStep (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else 3 * m + 1

/-- The trajectory from m contains n at a step with no earlier visit to 1. -/
def visits (m n : ℕ) : Prop :=
  ∃ j : ℕ, (collatzStep^[j]) m = n ∧ ∀ i < j, (collatzStep^[i]) m ≠ 1

/-- The k-th positive start, in increasing order, whose trajectory contains n. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ visits m n) (k - 1)

/-- Assuming the Collatz conjecture, the first two rows have the stated formulas. -/
theorem main :
    (∀ m : ℕ, 0 < m → ∃ j : ℕ, (collatzStep^[j]) m = 1) →
    (∀ k : ℕ, 0 < k → T 1 k = k) ∧
    (∀ k : ℕ, 0 < k → T 2 k = k + 1) := by
  sorry

end OMA.S_oeis_a299962
