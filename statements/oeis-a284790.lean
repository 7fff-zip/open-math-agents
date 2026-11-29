import Mathlib

/-!
# OEIS A284790: positions of 0 in the {1001->0}-transform of the Thue-Morse word

Source: https://oeis.org/A284790
Credit: Sudharsan Rajendiran

A284789 is the {1001->0}-transform of the Thue-Morse word A010060 (every block `1001` is replaced
by `0`, scanning from the left with non-overlapping replacements, as Mathematica StringReplace does),
and A284790 lists the positions of `0` in A284789: `1, 4, 5, 6, 7, 10, 11, 12, 14, ...` (offset 1).
Clark Kimberling conjectured (May 2017) that `a(n)/n → 3/2`.

Conventions: the Thue-Morse word is `t(j) = (sum of binary digits of j) mod 2`, `j ≥ 0`. The
transform `rep` scans a finite word from the left. Each output letter consumes at most four input
letters and its choice depends only on the next four input letters, so letter `i` (0-indexed) of the
transformed infinite word is letter `i` of `rep` applied to the Thue-Morse prefix of length
`4i + 8`. Positions in A284789 are 1-indexed, so `a(n) = nth zero (n - 1) + 1`; we state
`a(n+1)/(n+1) → 3/2`.
-/

namespace OMA.S_oeis_a284790

/-- The Thue-Morse word A010060. -/
def tm (j : ℕ) : ℕ :=
  (Nat.digits 2 j).sum % 2

/-- Left-to-right non-overlapping replacement of each block `1001` by `0`. -/
def rep : List ℕ → List ℕ
  | 1 :: 0 :: 0 :: 1 :: t => 0 :: rep t
  | x :: t => x :: rep t
  | [] => []

/-- A284789 (0-indexed): letter `i` of the {1001->0}-transform of the Thue-Morse word. -/
def w (i : ℕ) : ℕ :=
  (rep ((List.range (4 * i + 8)).map tm)).getD i 0

/-- A284790 (offset 1): the `n`-th position (1-indexed) of a `0` in A284789. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun i => w i = 0) (n - 1) + 1

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop
      (nhds (3 / 2)) := by
  sorry

end OMA.S_oeis_a284790
