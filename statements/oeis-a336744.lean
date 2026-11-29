import Mathlib

/-!
# A336744: bases where the digit-square-sum map has exactly three cycles

Source: https://oeis.org/A336744
Credit: @gaudinfrederic

Definition (OEIS): for `b > 1`, `S_{x^2,b}(m)` is the sum of the squares
of the base-`b` digits of `m`. Every orbit ends in a finite cycle, and
for a given `b` the union of the cycles is finite; `L(x^2,i)` denotes
the set of bases `b` whose associated set of cycles has exactly `i`
elements. The sequence is the set of known elements of `L(x^2,3)`.

Conjecture (folklore, verbatim in the comments of A336744):
`L(x^2,1) = {2, 4}` — the only bases with exactly one cycle are `2` and
`4`.

The source also recalls that a 1978 conjecture of Hasse and Prichett
describes `L(x^2,2)` (the description itself lives in the 1978 paper and
was later modified by Lorenzini–Melistas–Suresh–Suwama–Wang, so it is
not restated here), and asks whether `L(x^2,3)` is infinite — a question,
not a conjecture. `main` states the verbatim folklore conjecture.

## Encoding

* States `m ≥ 1` only: `0` is a trivial fixed point that would add a
  cycle; `Nat.digits b 0 = []` gives the harmless junk `Ssq b 0 = 0`.
* `PerPt b m`: `m ≥ 1` periodic — `S_b^t m = m` for some `t ≥ 1` (fixed
  points included at `t = 1`).
* `Cycles b`: the set of orbits of periodic points — the "set of cycles"
  of the source, rotations not counted twice. The orbit of `1` is always
  the `{1}` cycle, so `Cycles b = {{1}}` is "exactly one cycle".
-/

namespace OMA.S_oeis_a336744

/-- Sum of the squares of the base-`b` digits of `m`. -/
def Ssq (b m : ℕ) : ℕ := ((Nat.digits b m).map (· ^ 2)).sum

/-- `m` is a periodic point of `Ssq b`: `m ≥ 1` and `S_b^t m = m` for
some `t ≥ 1`. -/
def PerPt (b m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ t : ℕ, 1 ≤ t ∧ Nat.iterate (Ssq b) t m = m

/-- Forward orbit of `m`; for periodic `m` this is its cycle. -/
def Orb (b m : ℕ) : Set ℕ :=
  {x | ∃ j : ℕ, Nat.iterate (Ssq b) j m = x}

/-- The set of cycles of `Ssq b`: orbits of all periodic points
`m ≥ 1`. -/
def Cycles (b : ℕ) : Set (Set ℕ) :=
  {O | ∃ m : ℕ, PerPt b m ∧ O = Orb b m}

/-- The folklore conjecture on A336744: `L(x^2,1) = {2,4}` — a base
`b ≥ 2` has exactly one cycle (the `{1}` cycle of `1`) iff `b ∈ {2,4}`. -/
theorem main :
    {b : ℕ | 2 ≤ b ∧ Cycles b = {({1} : Set ℕ)}} = ({2, 4} : Set ℕ) := by
  sorry

end OMA.S_oeis_a336744
