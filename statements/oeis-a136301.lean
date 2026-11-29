import Mathlib

/-!
# OEIS A136301: Secret Santa derangement-probability frequencies, row 2^n versus A371761

Source: https://oeis.org/A136301
Credit: Sudharsan Rajendiran

In a Secret Santa drawing, persons `1..m` draw names in turn, and we consider the outcomes in which
only the last person draws their own name; the first `m - 1` persons then draw a derangement of
`1..m-1`. The pattern of an outcome records, for each person, whether their name was already drawn
when it is their turn (this fixes the probability of the outcome). The pattern always starts with 0
and ends with 1, 0, so it is fixed by its `m - 3` middle bits. A136301 is the table `H(r, j)`
(column `j ≥ 1` is the case of `m = j + 2` persons, rows `1 ≤ r ≤ 2^(j-1)`) counting the outcomes
whose middle bits, read as a binary number with the earliest person most significant, equal `r - 1`.

Peter Luschny conjectured (Apr 2024) that, with the table represented as in the Example section, row
`2^n` is row `n + 1` of A371761. As the table shows, row `2^n` is nonempty exactly from column
`j = n + 1` on, and the conjecture reads `H(2^n, n + k) = A371761(n + 1, k)` for `k ≥ 1` (we checked
this numerically; it also fixes the alignment). We state it for all `n ≥ 0`, `k ≥ 1`.

Conventions: persons are `Fin (j + 1)` (0-indexed, the last person omitted), outcomes are
derangements `σ` (person `i` draws name `σ i`), and the name of person `i` is already drawn at their
turn iff `σ k = i` for some `k < i`. The middle persons are `1 ≤ i ≤ j - 1`, and person `i` gives bit
`j - 1 - i` of `r - 1`. A371761(n, k), the number of Knuth girls-and-boys parades with `n` girls and
`k` boys that begin with a girl and end with a boy, is computed by the recurrence of the entry
program: `A(0, k) = [k = 0]` and `A(n, k) = Sum_{j=0..k} binomial(k + [j > 0], j + 1) A(n-1, k-j)`.
-/

namespace OMA.S_oeis_a136301

/-- A136301 as a table: `H r j` counts the derangements of `j + 1` drawers whose middle pattern
bits encode `r - 1` (earliest middle person most significant). -/
def H (r j : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin (j + 1)) =>
    (∀ i, σ i ≠ i) ∧
      ∀ i : Fin (j + 1), 1 ≤ i.val → i.val ≤ j - 1 →
        ((∃ k : Fin (j + 1), k < i ∧ σ k = i) ↔ Nat.testBit (r - 1) (j - 1 - i.val) = true)).card

/-- A371761(n, k), via the recurrence of the entry program. -/
def A : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ j ∈ Finset.range (k + 1),
      Nat.choose (k + if 0 < j then 1 else 0) (j + 1) * A n (k - j)

theorem main : ∀ n k : ℕ, 1 ≤ k → H (2 ^ n) (n + k) = A (n + 1) k := by
  sorry

end OMA.S_oeis_a136301
