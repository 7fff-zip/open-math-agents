import Mathlib

/-!
# A135535: primes of the form `4^k - 3`

Source: https://oeis.org/A135535
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` lists the primes of the form `4^k - 3`.

Context (verbatim in the entry): the sequence is "Involved in the
'New Mersenne Prime Conjecture' and in some generalizations of
Mersenne primes" - the `4^k - 3` primes are the candidates of one of
the New Mersenne Conjecture families. The associated conjecture (the
sequence is a conjectured-infinite prime family, cf. A050415) is that
there are infinitely many such primes.

`main` states that conjecture: infinitely many primes are of the form
`4^k - 3`.
-/

namespace OMA.S_oeis_a135535

/-- The conjecture attached to A135535 (the sequence is involved in
the New Mersenne Prime Conjecture): infinitely many primes have the
form `4^k - 3`. -/
theorem main :
    {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = 4 ^ k - 3}.Infinite := by
  sorry

end OMA.S_oeis_a135535
