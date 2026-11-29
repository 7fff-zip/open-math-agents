import Mathlib

/-!
# Bijection between noncrossing matchings on $2b$ points and Standard Young Tableaux of size $2 \times b$

Source: https://mathoverflow.net/questions/301472
Credit: @Aryan-Poonacha

The question (quoting Striker's survey) describes a map from the noncrossing (perfect)
matchings of `2b` points on a line to the standard Young tableaux of shape `2 × b` (two rows of
length `b`): each arc `(i, j)` with `i < j` puts `i` in the first row and `j` in the second row.
The asker does not see why this map is injective or surjective. The claim stated here is that
the map is a well-defined bijection:

* for every noncrossing perfect matching there is exactly one standard Young tableau of shape
  `2 × b` whose first row consists exactly of the smaller endpoints of the arcs and whose
  second row consists exactly of the larger endpoints (the rows of a tableau increase, so the
  tableau is determined by the sets of entries of its rows);
* every standard Young tableau of shape `2 × b` arises in this way from exactly one
  noncrossing perfect matching.

Conventions: the `2b` points are `0 < 1 < ⋯ < 2b - 1` (the elements of `Fin (2 * b)`) rather
than `1, …, 2b`, and the tableau entries are the same `2b` numbers. A perfect matching is
encoded by its partner map `m`, a permutation with `m i ≠ i` and `m (m i) = i`; its arcs are
the pairs `{i, m i}`. Two arcs `{a, m a}` and `{c, m c}` cross when `a < c < m a < m c`.
-/

namespace OMA.S_mo_301472

/-- `m` is the partner map of a perfect matching: no point is matched with itself, and the
partner of the partner of `i` is `i`. -/
def IsPerfectMatching {N : ℕ} (m : Equiv.Perm (Fin N)) : Prop :=
  ∀ i, m i ≠ i ∧ m (m i) = i

/-- No two arcs `{a, m a}` and `{c, m c}` cross, that is, never `a < c < m a < m c`. -/
def IsNoncrossing {N : ℕ} (m : Equiv.Perm (Fin N)) : Prop :=
  ∀ a c : Fin N, a < c → c < m a → ¬ m a < m c

/-- A standard Young tableau of shape `2 × b` (two rows of length `b`) with entries
`0, 1, …, 2b - 1`: a bijection from the cells `(row, column)` to the entries, increasing along
each row and down each column. -/
structure SYT (b : ℕ) where
  entry : Fin 2 × Fin b ≃ Fin (2 * b)
  row_lt : ∀ (r : Fin 2) (j k : Fin b), j < k → entry (r, j) < entry (r, k)
  col_lt : ∀ j : Fin b, entry (0, j) < entry (1, j)

/-- The map of the question sends the matching `m` to the tableau `T`: the first row of `T`
holds exactly the smaller endpoints `i < m i` of the arcs, and the second row exactly the larger
endpoints `m i < i`. -/
def Corresponds {b : ℕ} (m : Equiv.Perm (Fin (2 * b))) (T : SYT b) : Prop :=
  ∀ i : Fin (2 * b), ((∃ j, T.entry (0, j) = i) ↔ i < m i) ∧ ((∃ j, T.entry (1, j) = i) ↔ m i < i)

theorem main :
    ∀ b : ℕ,
      (∀ m : Equiv.Perm (Fin (2 * b)), IsPerfectMatching m → IsNoncrossing m →
        ∃! T : SYT b, Corresponds m T) ∧
      (∀ T : SYT b, ∃! m : Equiv.Perm (Fin (2 * b)),
        IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T) := by
  sorry

end OMA.S_mo_301472
