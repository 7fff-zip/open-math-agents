import Mathlib

/-!
# A082235: Triangular numbers obtained as a concatenation of successive terms of A081847.

Source: https://oeis.org/A082235
(the underlying sequence is https://oeis.org/A081847)

A081847 (Amarnath Murthy, Apr 10 2003): a(1) = 1, a(n) = smallest positive number such that
the concatenation of a(n-1) and a(n) is a triangular number not obtained earlier.
Data 1, 5, 5, 28, 50, 50, 403, 651, 511, 566, ...

A082235 (Amarnath Murthy, Apr 10 2003) lists those concatenations: 15, 55, 528, 2850, 5050, ...

Conjecture (from the COMMENTS section of A082235, Amarnath Murthy):
Every triangular number other than 3, 6 and 10 is a member. (This is a re-arrangement of
triangular numbers barring 3,6 and 10).

Formalization notes.
* Offset 1 for A081847: `a 1 = 1`, and for `n >= 2` the term `a n` is computed from the state
  after `n - 2` steps. The state carries the previous term together with the finite set of
  triangular numbers already obtained as concatenations, so not obtained earlier means not
  equal to any concatenation of a(i-1), a(i) for 2 <= i < n.
* Concatenation `concat x y = x * 10 ^ (number of decimal digits of y) + y`, i.e. decimal
  digits of x followed by those of y; all terms a(n) are positive, so this is the usual
  concatenation of decimal strings.
* The least such m is taken with `sInf` (which would be 0 for an empty set; the set is in fact
  always nonempty, since there are infinitely many triangular numbers with any given prefix).
* A082235 is formalized as the set of its terms, `concat (a (n-1)) (a n)` for `n >= 2`.
* Triangular numbers are k(k+1)/2 for k >= 0. The conjecture literally also covers 0 and 1,
  but these can never be a concatenation of two positive numbers (any such concatenation is
  at least 11), so 0 and 1 are clearly not intended; they are excluded (hypothesis 1 < t) to
  state the strongest nontrivial reading. 3, 6 and 10 are excluded as in the conjecture.
-/

namespace OMA.S_oeis_a082235

/-- Decimal concatenation of `x` and `y`: the digits of `x` followed by the decimal digits of
`y` (written without leading zeros). For `y > 0` this is the usual concatenation. -/
def concat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- `t` is a triangular number `k(k+1)/2` (here `k = 0` and `k = 1` give `0` and `1`). -/
def IsTriangular (t : ℕ) : Prop := ∃ k : ℕ, t = k * (k + 1) / 2

/-- One step of the construction of A081847. The state is the pair (previous term `p`, finite
set `S` of triangular numbers obtained so far as concatenations). The new term is the least
`m > 0` such that `concat p m` is triangular and not in `S`; then `concat p m` is added. -/
noncomputable def next (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  let m := sInf {m : ℕ | 0 < m ∧ IsTriangular (concat st.1 m) ∧ concat st.1 m ∉ st.2}
  (m, insert (concat st.1 m) st.2)

/-- The state after `n` steps, starting from `a(1) = 1` and no triangular number obtained. -/
noncomputable def state (n : ℕ) : ℕ × Finset ℕ := next^[n] (1, ∅)

/-- A081847(n) for `n ≥ 1` (offset 1): `a 1 = 1`, `a 2 = 5`, `a 3 = 5`, `a 4 = 28`, ... -/
noncomputable def a (n : ℕ) : ℕ := (state (n - 1)).1

/-- The terms of A082235: the triangular numbers `concat (a (n-1)) (a n)` for `n ≥ 2`
(15, 55, 528, 2850, 5050, ...). -/
def A082235Set : Set ℕ := {t | ∃ n ≥ 2, t = concat (a (n - 1)) (a n)}

/-- The conjecture: every triangular number other than 3, 6 and 10 (and other than the
trivial values 0 and 1, see the formalization notes) is a term of A082235. -/
theorem main : ∀ t : ℕ, IsTriangular t → 1 < t → t ≠ 3 → t ≠ 6 → t ≠ 10 →
    t ∈ A082235Set := by
  sorry

end OMA.S_oeis_a082235
