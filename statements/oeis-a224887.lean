import Mathlib

/-!
# Honaker trios (OEIS A224887)

Source: https://oeis.org/A224887
Credit: @jarrettbranch

A Honaker trio is a triple of consecutive primes `p < q < r` with `p ∣ qr + 1`. The known trios are
`(2, 3, 5)`, `(3, 5, 7)`, `(61, 67, 71)`. The comments: *Caldwell & Cheng show that there are only 3
Honaker trios below 2*10^17 and that these are the only Honaker trios if the Cramér-Granville
conjecture is satisfied with a constant M < 199262*; the keywords "fini,full" are *only
conjectured*.

Conventions:
* `q = nextPrime p`, `r = nextPrime q`, where `nextPrime p` is the least prime `> p`. A trio is
  determined by `p`.
* `main` states that the three known trios are the only ones.
-/

namespace OMA.S_oeis_a224887

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}

/-- The Honaker trios are exactly the three known ones. -/
theorem main : {p : ℕ | p.Prime ∧ p ∣ nextPrime p * nextPrime (nextPrime p) + 1} = {2, 3, 61} := by
  sorry

end OMA.S_oeis_a224887
