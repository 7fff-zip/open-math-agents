import Mathlib

/-!
# OEIS A381464: Lexicographically earliest positive sequence with a(n) = a(a(n))/n

Source: https://oeis.org/A381464
Credit: Sudharsan Rajendiran

A381464 is the lexicographically earliest positive integer sequence satisfying `a(a(n)) = n a(n)`.
The entry computes it by a single forward check: when extending the sequence at `a(k)`, if `k`
equals an earlier term `a(m)` then `a(k) = m a(m)` is forced; otherwise `a(k) = k + c` with the least
`c > 0` such that `k + c` is not an earlier term. After choosing `a(k)`, the value `a(a(k)) = k a(k)`
is recorded. It is conjectured that this check is sufficient, i.e. the recorded value `a(a(k))` has
never been assigned before (the PARI program of the entry reports a failure exactly in that case),
and that the shift `c` is always `< 3`. We state both conjectures for the PARI algorithm.

Conventions: the algorithm state is a function `v : ℕ → ℕ` with `v i = 0` meaning position `i` is
still unassigned; initially only `v 1 = 1`. `st n` is the state after processing `k = n + 1`, so
`k ≥ 2` is processed starting from `st (k - 2)`. As in the PARI program, a free choice takes the
least `t ≥ 1` with position `k + t` unassigned (positions beyond `k` are assigned exactly when they
are earlier terms). `a n = st (n - 1) n` (offset 1) reproduces the listed data, and both
conjectures hold for `k ≤ 3000` (checked numerically).
-/

namespace OMA.S_oeis_a381464

/-- Choose `a(k)` from state `v`: keep a forced value, otherwise take `k + t` with the least
`t ≥ 1` such that position `k + t` is unassigned. -/
noncomputable def fill (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  if v k = 0 then Function.update v k (k + sInf {t : ℕ | 1 ≤ t ∧ v (k + t) = 0}) else v

/-- Process index `k`: choose `a(k)`, then record `a(a(k)) = k a(k)`. -/
noncomputable def step (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  Function.update (fill v k) (fill v k k) (k * fill v k k)

/-- The state after processing `k = n + 1`. -/
noncomputable def st : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 1 then 1 else 0
  | n + 1 => step (st n) (n + 2)

/-- A381464(n) (offset 1), as computed by the algorithm. -/
noncomputable def a (n : ℕ) : ℕ := st (n - 1) n

theorem main :
    ∀ k : ℕ, 2 ≤ k →
      fill (st (k - 2)) k (fill (st (k - 2)) k k) = 0 ∧
      (st (k - 2) k = 0 → fill (st (k - 2)) k k < k + 3) := by
  sorry

end OMA.S_oeis_a381464
