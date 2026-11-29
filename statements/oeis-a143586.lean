import Mathlib

/-!
# OEIS A143586: Length of row n of the Kolakoski fan A143477

Source: https://oeis.org/A143586
Credit: Sudharsan Rajendiran

The Kolakoski fan A143477 is built from the Kolakoski sequence `K = 1, 2, 2, 1, 1, 2, 1, ...`
(A000002): row 1 is `1`, and row `n` starts with `K(n)` and is obtained by Kolakoski substitution
from row `n - 1`: the terms of row `n - 1` are the lengths of the successive runs of row `n`, whose
values alternate between `K(n)` and `3 - K(n)`. A143586(n) is the length of row `n`
(1, 1, 2, 4, 6, 9, 13, ...). The entry (Clark Kimberling, Aug 25 2008) conjectures that `lim L(n+1)/L(n) = 3/2`.

Conventions: `kolList k` is the list obtained from `[1, 2, 2]` by appending `k` further runs of the
Kolakoski self-description (run `r`, 0-based, has value `1` for even `r` and `2` for odd `r` and
length equal to the `r`-th term, 0-based); `K n` (1-based) is the `(n-1)`-th entry of `kolList n`,
which is long enough. Rows are lists; row `0` is a dummy empty list.
-/

namespace OMA.S_oeis_a143586

/-- Prefixes of the Kolakoski sequence: `[1, 2, 2]` followed by `k` more runs. -/
def kolList : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | k + 1 =>
    let l := kolList k
    l ++ List.replicate (l.getD (k + 2) 1) (if (k + 2) % 2 = 0 then 1 else 2)

/-- The Kolakoski sequence A000002 (1-based): `K 1 = 1, K 2 = 2, K 3 = 2, K 4 = 1, ...`. -/
def K (n : ℕ) : ℕ := (kolList n).getD (n - 1) 0

/-- Kolakoski substitution: the entries of `l` are the run lengths, run values alternate between
`s` and `3 - s`, starting with `s`. -/
def expand (s : ℕ) (l : List ℕ) : List ℕ :=
  (List.range l.length).flatMap fun i => List.replicate (l.getD i 0) (if i % 2 = 0 then s else 3 - s)

/-- Row `n` of the Kolakoski fan A143477 (row `1` is `[1]`). -/
def row : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => expand (K (n + 2)) (row (n + 1))

/-- A143586(n): the length of row `n` of the Kolakoski fan. -/
def L (n : ℕ) : ℕ := (row n).length

theorem main :
    Filter.Tendsto (fun n : ℕ => (L (n + 1) : ℝ) / L n) Filter.atTop (nhds (3 / 2)) := by
  sorry

end OMA.S_oeis_a143586
