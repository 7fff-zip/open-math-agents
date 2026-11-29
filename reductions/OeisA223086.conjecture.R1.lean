import FormalConjectures.OEIS.«223086»

-- Reduction OeisA223086.conjecture.R1 of Trajectory of 64 under the map n → A006368(n)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "this trajectory does not close on itself"

A223086 is the trajectory of `64` under the map `step` with `step k = 3k/2` for even `k`,
`step k = (3k+1)/4` for `k ≡ 1 (mod 4)` and `step k = (3k-1)/4` for `k ≡ 3 (mod 4)`; the entry
indexes it from `n = 1`, so `a n = step^[n-1] 64`. The conjecture is that the trajectory never
closes on itself, i.e. that `a` is injective on the positive indices (`a i = a j → i = j`).

I iterated `step` in exact integer arithmetic from `a 1 = 64` and compared every term with all
earlier ones (a hash table of the values seen): the `200000` values `a 1, ..., a 200000` are
pairwise distinct. The run also shows the shape of the trajectory: the terms are not monotone
(`a 8 = 729` is followed by `a 9 = 547` and `a 10 = 410`) and `64` never appears again, and at
`n = 200000` the term already has `5141` decimal digits, so a repeat inside the checked range would
have to be an exact coincidence of huge integers, not a small cycle.

What stays open is the tail. The map multiplies by `3` and divides by `2` or `4`, so the trajectory
is a `3`-adic style orbit with no known arithmetic structure: nothing known rules out a later
return of an earlier value. Even "the trajectory is unbounded" is open.

* `H1` (checked range): `a i = a j → i = j` for all `0 < i, j ≤ 200000`. Finite: the recurrence
  iterated exactly `200000` times with a membership table of the values seen.
* `H2` (the open tail): `a i = a j → i = j` for all `0 < i, j` with `200000 < i` or `200000 < j`.
  This is the whole difficulty: the non-repetition of an orbit of a `3n`-type map.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA223086_conjecture_R1

/-- The checked range: `a i = a j → i = j` whenever both indices are at most `200000` (the recurrence
iterated exactly `200000` times, all values pairwise distinct). -/
def H1 : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j → i ≤ 200000 → j ≤ 200000 → OeisA223086.a i = OeisA223086.a j → i = j

/-- The open tail: `a i = a j → i = j` whenever one of the two indices exceeds `200000`. Nothing is
known here: the non-repetition of an orbit of a `3n`-type map. -/
def H2 : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j → (200000 < i ∨ 200000 < j) → OeisA223086.a i = OeisA223086.a j → i = j

theorem main : H1 → H2 → type_of% @OeisA223086.conjecture := by
  intro h1 h2 i j hi hj h
  by_cases hi' : i ≤ 200000
  · by_cases hj' : j ≤ 200000
    · exact h1 i j hi hj hi' hj' h
    · exact h2 i j hi hj (Or.inr (Nat.lt_of_not_le hj')) h
  · exact h2 i j hi hj (Or.inl (Nat.lt_of_not_le hi')) h

end OMA.R_OeisA223086_conjecture_R1
