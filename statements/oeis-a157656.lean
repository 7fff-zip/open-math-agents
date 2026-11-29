import Mathlib

/-!
# OEIS A157656: maximal number of distinct reachable sets in an n-room labyrinth

Source: https://oeis.org/A157656
Credit: Sudharsan Rajendiran

A157656(n) is the maximal possible number of states in a minimal deterministic automaton
equivalent to an `n`-state nondeterministic automaton over a 1-symbol alphabet. We use the
alternative definition given in the entry: in a labyrinth of `n` rooms with a start room and
one-way corridors, let `R(k)` be the set of rooms reachable from the start room by passing through
exactly `k` corridors; `a(n)` is the largest possible number of distinct sets among
`R(0), R(1), R(2), ...`.

Conjecture (Rustem Aidagulov): `a(n) = A059100(n-1) = (n-1)^2 + 2` holds only for all `n < 20` and
for `n = 22` and `n = 23`. We state that the set of `n ≥ 1` (the offset) with
`a(n) = (n-1)^2 + 2` is exactly `{1, ..., 19} ∪ {22, 23}`.

Conventions: rooms are `Fin n`; the corridors are an arbitrary relation `E` on rooms (a corridor
from `u` to `v` when `E u v`; corridors from a room to itself are allowed, as transitions of an
automaton may be loops).
-/

namespace OMA.S_oeis_a157656

/-- `reach E s k`: the rooms reachable from `s` through exactly `k` corridors. -/
def reach {n : ℕ} (E : Fin n → Fin n → Prop) (s : Fin n) : ℕ → Set (Fin n)
  | 0 => {s}
  | k + 1 => {v | ∃ u ∈ reach E s k, E u v}

/-- The number of distinct sets among `R(0), R(1), ...`. -/
noncomputable def numDistinct {n : ℕ} (E : Fin n → Fin n → Prop) (s : Fin n) : ℕ :=
  (Set.range (reach E s)).ncard

/-- A157656(n): the maximum of `numDistinct` over all labyrinths with `n` rooms. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (E : Fin n → Fin n → Prop) (s : Fin n), numDistinct E s = m}

theorem main : {n : ℕ | 1 ≤ n ∧ a n = (n - 1) ^ 2 + 2} = Set.Icc 1 19 ∪ {22, 23} := by
  sorry

end OMA.S_oeis_a157656
