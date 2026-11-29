import Mathlib

/-!
# OEIS A227202: every prime eventually joins the primitive-root chain started at 2

Source: https://oeis.org/A227202
Credit: @Timochouk

A227202 starts at `2`. Each later term is the least prime `q` greater than the previous term `p`
such that `p` is a primitive root modulo `q`. It reads `2, 3, 5, 7, 11, 13, 19, 23, 47, 59, …`.
For example, after `13` comes `19` and not `17`: the Legendre symbol `(13/17)` is `1`, so `13` is
a square mod `17` and not a primitive root, while `(13/19) = -1`. The entry also starts the same
rule at primes missing from the sequence: `17` reaches the sequence at `23`, `29` through `41`
at `47`, and `31` at `47`. It records the conjecture

  all primes will join this sequence eventually.

Conventions. `next p` is the least prime `q > p` such that `p` is a primitive root modulo `q`
(the order of `p` in `ZMod q` is `q - 1`). A prime `r` joins the sequence when some iterate
`next^[m] r` is a term `next^[n] 2` of the sequence. If, for some `p` reached on the way, no such
`q` existed, `next p` would be `0`, the sequence would stop there, and the statement would fail
for that `p`. The conjecture implicitly asserts that this never happens. These definitions
reproduce the first `22` terms of the entry and the three examples above (checked by computer).

The entry also states `a(n) < Prime[n*E]`. That conjecture is not formalized here, because it
does not say how the non-integer index `n*E` is rounded.

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a227202

/-- The least prime `q > p` such that `p` is a primitive root modulo `q`. -/
noncomputable def next (p : ℕ) : ℕ :=
  sInf {q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)}

/-- The conjecture of A227202: starting from any prime, iterating `next` eventually reaches a
term of the sequence `2, next 2, next (next 2), …`. -/
theorem main : ∀ r : ℕ, r.Prime → ∃ m n : ℕ, next^[m] r = next^[n] 2 := by
  sorry

end OMA.S_oeis_a227202
