import Mathlib

/-!
# OEIS A372485: positions of local minima of the single-loser probability of A372422

Source: https://oeis.org/A372485
Credit: Sudharsan Rajendiran

In the procedure of A372422, a group of `j >= 2` people each toss a fair coin; the `k` people who
toss heads (each `k` with probability `C(j,k)/2^j`) form the new group and the procedure is
repeated; it succeeds if the group reaches exactly one person and fails if it reaches zero people.
Let `p n` be the probability of success starting with `n` people (A372482/A372483:
1, 2/3, 5/7, 76/105, ...). A372485 (offset 1) lists the positions `n` of the local minima of `p`
(terms 2, 8, 19, 40, 81, 163, 328). Hugo Pfoertner (May 2024) writes that it is conjectured that
`lim_{n -> oo} a(n+1)/a(n) = 2`. We state this conjecture.

Conventions: `p 0 = 0`, `p 1 = 1`, and for `n >= 2`,
`p n = (Sum_{k < n} C(n,k) p(k) / 2^n) / (1 - 1/2^n)` (the self-loop `k = n` solved out), computed in `ℚ`
through the list table `ptab`. A position `n >= 1` is a local minimum when
`p (n-1) > p n` and `p (n+1) > p n` (strict); with `p 0 = 0` this makes `n = 1` not a local minimum, as in the
data. `a k = Nat.nth IsLoc (k - 1)`.
-/

namespace OMA.S_oeis_a372485

/-- The success probability for `n = l.length` people, given the values `l` for fewer people. -/
def next (l : List ℚ) : ℚ :=
  if l.length = 0 then 0 else if l.length = 1 then 1 else
    (∑ k ∈ Finset.range l.length, (l.length.choose k : ℚ) * l.getD k 0 / 2 ^ l.length) /
      (1 - 1 / 2 ^ l.length)

/-- The table `[p 0, ..., p (m-1)]`. -/
def ptab : ℕ → List ℚ
  | 0 => []
  | m + 1 => ptab m ++ [next (ptab m)]

/-- A372482(n)/A372483(n): the probability of ending with a single person, starting with `n`. -/
def p (n : ℕ) : ℚ := (ptab (n + 1)).getD n 0

/-- `n` is a position of a local minimum of `p`. -/
def IsLoc (n : ℕ) : Prop := 1 ≤ n ∧ p (n - 1) > p n ∧ p (n + 1) > p n

/-- A372485(k): the `k`-th position of a local minimum (offset 1). -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth IsLoc (k - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a372485
