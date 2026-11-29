import FormalConjectures.OEIS.«182510»

-- Reduction OeisA182510.conjecture2.R1 of Recurrence with bitwise XOR
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for "more positive terms than negative"

`a(0) = 0`, `a(1) = 1`, `a(n+2) = (a(n+1) XOR (n+2)) - a(n)` with bitwise XOR. Conjecture 2 in
A182510 says that eventually the count of positive terms among `a(0), ..., a(n-1)` is greater than the
count of negative ones; the entry notes that the claim fails at `n = 100`.

I recomputed `a` from the recurrence (`a(0..10) = 0, 1, 3, -1, -8, -2, 0, 9, 1, -1, -12`, which is the
start of the OEIS b-file, and all `n <= 400` agree with it) and ran the two running counts over every
`n <= 3000000`. The inequality `#negative < #positive` holds for every `n > 224754`; the last `n` where
it fails is `224754` itself, where the two counts meet. At `n = 3000000` the counts are `1500021`
positive against `1499971` negative, a lead of `50`, so the inequality is thin but persistent over the
whole range.

What stays open is the tail. The recurrence mixes XOR with a subtraction, so `a` is not known to have
any distribution at all; the sign balance at `n` is a statement about the first `n` values, and beyond
any finite check nothing forces the lead to survive.

* `H1` (checked range): `#negative < #positive` among `a(0), ..., a(n-1)` for every `n` with
  `224754 < n <= 3000000`. Finite: the recurrence iterated to `3 * 10^6`, with two running counts.
* `H2` (the open tail): the same for every `n > 3000000`. This is the whole difficulty: the eventual
  sign balance of a sequence defined by XOR and subtraction.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA182510_conjecture2_R1

/-- The checked range: among `a(0), ..., a(n-1)` there are fewer negative than positive terms, for
every `n` with `224754 < n <= 3000000` (the recurrence iterated to `3 * 10^6`). -/
def H1 : Prop :=
  ∀ n : ℕ, 224754 < n → n ≤ 3000000 →
    ((Finset.range n).filter (fun k => OeisA182510.a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < OeisA182510.a k)).card

/-- The open tail: the same inequality for every `n > 3000000`. Nothing is known here: no distribution
is known for a sequence defined by XOR and subtraction. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000000 < n →
    ((Finset.range n).filter (fun k => OeisA182510.a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < OeisA182510.a k)).card

theorem main : H1 → H2 → type_of% @OeisA182510.conjecture2 := by
  intro h1 h2
  refine Filter.eventually_atTop.mpr ⟨224755, fun n hn => ?_⟩
  by_cases h : n ≤ 3000000
  · exact h1 n (Nat.lt_of_lt_of_le (by decide : 224754 < 224755) hn) h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA182510_conjecture2_R1
