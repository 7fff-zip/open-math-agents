import Mathlib

/-!
# OEIS A229610: prime array where each prime p is followed by the least prime > 3p

Source: https://oeis.org/A229610
Credit: Sudharsan Rajendiran

A229610 is the array in which each row starts with the least prime not in a previous row, and each
prime `p` in a row is followed by the least prime `> 3p`. Clark Kimberling conjectured that for each
row `r(k)` the limit of `r(k)/3^k` exists, and that for rows 1 to 4 the limits are `0.928655...`,
`1.447047...`, `2.038260...`, `4.753271...`. We state the existence of the limit for every row, and
for rows 1 to 4 that the limit lies in the interval given by the truncated decimals (e.g.
`0.928655 ≤ c < 0.928656`). The entry also conjectures that row 1 is A076656 (true by definition)
and that column 1 is A164958 (whose stated definition is ambiguous); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/3^k` (with `k ≥ 1`) is `T r (k-1) / 3^k`, i.e. we take the limit
of `T r k / 3^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229610

/-- The least prime `> 3p`. -/
noncomputable def step (p : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ 3 * p < q}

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

/-- `c` is the limit of `r(k)/3^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 3 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.928655 : ℝ) ≤ c ∧ c < 0.928656) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (1.447047 : ℝ) ≤ c ∧ c < 1.447048) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (2.038260 : ℝ) ≤ c ∧ c < 2.038261) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (4.753271 : ℝ) ≤ c ∧ c < 4.753272) := by
  sorry

end OMA.S_oeis_a229610
