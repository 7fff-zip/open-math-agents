import Mathlib

/-!
# Number of elements in $\mathrm{GL}(n,p)$ with maximal order

Source: https://mathoverflow.net/questions/359821/number-of-elements-in-mathrmgln-p-with-maximal-order
Credit: @xor2k

The question (MathOverflow 359821) reads:
  I learned reading this question that $\mathrm{GL}(n,p)$ elements have at most a
  multiplicative order of $p^n -1$.
  I would like to know how many matrices have an order of exactly $p^n -1$. Do they represent a
  majority of matrices in $\mathrm{GL}(n,p)$?

What is stated: the yes-or-no question Do they represent a majority of matrices in GL(n,p)?,
read as the claim that for every prime `p` and every `n ≥ 1`, more than half of the elements of
`GL(n, p)` have multiplicative order exactly `p^n - 1`. The first question (how many such
matrices there are) asks for a count without a candidate formula in the post and is not stated;
the premise that orders are at most `p^n - 1` is not stated either.

Conventions and reading choices:
* `GL(n,p)` is `GL (Fin n) (ZMod p)`, the invertible `n × n` matrices over the field with `p`
  elements; the order of an element is `orderOf` in this group.
* A majority means strictly more than half: `|GL(n,p)| < 2 * #{g | orderOf g = p^n - 1}`.
* The question names no particular `n` or `p`, so the claim is read for all primes `p` and all
  `n ≥ 1` (`n = 0` is excluded: `GL(0,p)` is trivial and `p^0 - 1 = 0`).
-/

namespace OMA.S_mo_359821

/-- For every prime `p` and every `n ≥ 1`, the elements of `GL(n, p)` of order exactly `p^n - 1`
form a strict majority of `GL(n, p)`. -/
theorem main :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 1 ≤ n →
      Nat.card (GL (Fin n) (ZMod p)) <
        2 * Nat.card {g : GL (Fin n) (ZMod p) // orderOf g = p ^ n - 1} := by
  sorry

end OMA.S_mo_359821
