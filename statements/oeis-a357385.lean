import Mathlib

/-!
# A357385: first differences of the number of distinct exponents in n!

Source: https://oeis.org/A357385
Credit: @gaudinfrederic

Definition (OEIS): `a(n) = A071626(n+1) - A071626(n)`, where
`A071626(n)` is the number of distinct exponents in the prime
factorization of `n!`.

Conjecture (verbatim in the entry): "The only distinct terms of this
sequence are -1, 0 and 1." `main` states that conjecture: every first
difference of `A071626` lies in `{-1, 0, 1}` (the second listed
conjecture concerns asymptotic densities and is not formalized here).

## Encoding

* `Nat.factorization N` is the prime factorization of `N` as a
  finitely supported function `ℕ →₀ ℕ`; its `support` is the set of
  prime divisors and its image on the support is the set of exponents
  occurring in `N`, so `dcount n` is `A071626 n`.
* `main`: `(dcount (n+1) - dcount n : ℤ) ∈ {-1, 0, 1}` for all `n`.
-/

namespace OMA.S_oeis_a357385

/-- `A071626 n`: the number of distinct exponents occurring in the
prime factorization of `n!`. -/
def dcount (n : ℕ) : ℕ :=
  (n.factorial.factorization.support.image
    (fun p => n.factorial.factorization p)).card

/-- The conjecture in A357385: the first difference of `A071626` only
ever takes the values `-1`, `0` and `1`. -/
theorem main :
    ∀ n : ℕ, (dcount (n + 1) : ℤ) - dcount n ∈
      ({-1, 0, 1} : Finset ℤ) := by
  sorry

end OMA.S_oeis_a357385
