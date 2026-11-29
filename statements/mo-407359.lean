import Mathlib

/-!
# Probability that $k$ random subsets of a fixed size covers a set

Source: https://mathoverflow.net/questions/407359
Credit: @Aryan-Poonacha

Question (Ordinary, MathOverflow 407359, 2021; CC BY-SA 4.0). Let `A = {1, …, n}`. Now, we
uniformly randomly select `k` subsets `A_i` of size `d` from `A`. What is the probability that
`⋃_i A_i = A`?

`main` states the value given in the accepted answer (Iosif Pinelis):
`∑_{r=0}^{n} (-1)^r C(n,r) C(n-r,d)^k / C(n,d)^k`.

Translation choices:
* `A` is `Fin n`. The `k` subsets are drawn independently, each uniform over the `d`-element
  subsets of `A`, so the same subset may be drawn more than once. This is the standard reading
  of the source and the one the accepted answer uses. The sample space is the set of all
  `k`-tuples of `d`-element subsets, each tuple equally likely;
* the probability is the number of tuples whose union is all of `A`, divided by the number of
  tuples;
* `d ≤ n` is assumed, since otherwise `A` has no subset of size `d`. No other restriction is
  put on `n`, `k`, `d`, so the degenerate values `n = 0`, `k = 0`, `d = 0` are included.
-/

namespace OMA.S_mo_407359

open Finset

/-- The sample space: all `k`-tuples `(A_0, …, A_{k-1})` of `d`-element subsets of `Fin n`. -/
def samples (n k d : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  Fintype.piFinset fun _ => powersetCard d univ

/-- The tuples whose union `⋃_i A_i` is the whole set. -/
def covering (n k d : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  (samples n k d).filter fun A => univ.biUnion A = univ

/-- The probability that `k` independent uniform `d`-element subsets of an `n`-element set
cover the set. -/
def coverProbability (n k d : ℕ) : ℚ :=
  ((covering n k d).card : ℚ) / ((samples n k d).card : ℚ)

/-- The probability that `k` independent uniformly random `d`-element subsets of `{1, …, n}`
cover `{1, …, n}` is `∑_{r=0}^{n} (-1)^r C(n,r) C(n-r,d)^k / C(n,d)^k`. -/
theorem main : ∀ n k d : ℕ, d ≤ n →
    coverProbability n k d =
      (∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((n - r).choose d : ℚ) ^ k) /
        (n.choose d : ℚ) ^ k := by
  sorry

end OMA.S_mo_407359
