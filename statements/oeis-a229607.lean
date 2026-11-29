import Mathlib

/-!
# OEIS A229607: prime array where each prime p is followed by the greatest prime < 2p

Source: https://oeis.org/A229607
Credit: Sudharsan Rajendiran

A229607 is the square array in which each row starts with the least prime not in a previous row,
and each prime `p` in a row is followed by the greatest prime `< 2p`. Clark Kimberling conjectured
that for each row `r(k)` the limit of `r(k)/2^k` exists, and that for rows 1 to 4 the limits are
`0.303976...`, `4.249137...`, `6.857407...`, `12.235210...`. We state the existence of the limit
for every row, and for rows 1 to 4 that the limit lies in the interval given by the truncated
decimals (e.g. `0.303976 ≤ c < 0.303977`). The entry also conjectures that row 1 is A006992 (true by
definition) and that column 1 is A104272 (false, as noted in the entry by Pontus von Brömssen:
column 1 is A164368); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/2^k` (with `k ≥ 1`) is `T r (k-1) / 2^k`, i.e. we take the limit
of `T r k / 2^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229607

/-- The greatest prime `< 2p` (the greatest prime `≤ 2p - 1`). -/
def step (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (2 * p - 1)

/-- The list of the starts of the first `r` rows: each start is the least prime not occurring in
any previous row (a previous row with start `s` is `s, step s, step (step s), ...`). -/
noncomputable def starts : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    starts r ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}]

/-- The start of row `r` (0-indexed). -/
noncomputable def start (r : ℕ) : ℕ :=
  (starts (r + 1)).getD r 0

/-- The array entry: term `k` (0-indexed) of row `r` (0-indexed). -/
noncomputable def T (r k : ℕ) : ℕ :=
  step^[k] (start r)

/-- `c` is the limit of `r(k)/2^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 2 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.303976 : ℝ) ≤ c ∧ c < 0.303977) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (4.249137 : ℝ) ≤ c ∧ c < 4.249138) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (6.857407 : ℝ) ≤ c ∧ c < 6.857408) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (12.235210 : ℝ) ≤ c ∧ c < 12.235211) := by
  sorry

end OMA.S_oeis_a229607
