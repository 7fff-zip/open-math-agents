import Mathlib

/-!
# A309420: Decimal expansion of 4/(3*Pi-8)

Source: https://oeis.org/A309420

Conjecture (from the comment section of the entry): Conjecturally, this can be computed
using a recursion formula discovered by an algorithm called The Ramanujan Machine:

                              1*1
  4/(3*Pi-8)  =  3 - --------------------
                                2*3
                     6 - ----------------
                                  3*5
                         9 - ------------
                                    4*7
                             12 - --------
                                  15 - ...  .

That is, 4/(3*Pi-8) = 3 - 1*1/(6 - 2*3/(9 - 3*5/(12 - 4*7/(15 - ...)))): the partial
denominators are 3, 6, 9, 12, 15, ... (3*m for m >= 1) and the m-th partial numerator,
m >= 1, is m*(2*m-1) (1*1, 2*3, 3*5, 4*7, ...), each subtracted.

Formalization notes.
* We use Mathlib's generalized continued fractions `GenContFract`, which describe
  h + a_0/(b_0 + a_1/(b_1 + a_2/(b_2 + ...))). Here h = 3 and, for n >= 0 (0-indexed),
  a_n = -((n+1)*(2*n+1)) and b_n = 3*(n+2). So a_0/b_0 = -(1*1)/6, a_1/b_1 = -(2*3)/9,
  a_2/b_2 = -(3*5)/12, a_3/b_3 = -(4*7)/15, ..., which is exactly the displayed fraction
  (the minus signs of the display are carried by the partial numerators).
* The value of an infinite continued fraction is, by definition, the limit of its
  convergents. `GenContFract.convs g n` is the n-th convergent A_n/B_n computed from the
  standard continuant recurrences (convs 0 = 3, convs 1 = 3 - 1/6, convs 2 = 3 - 1/(6 - 6/9),
  ...). The conjecture is that these convergents tend to 4/(3*Pi-8) = 2.80745499...
-/

namespace OMA.S_oeis_a309420

/-- The continued fraction 3 - 1*1/(6 - 2*3/(9 - 3*5/(12 - 4*7/(15 - ...)))), written as
h + a_0/(b_0 + a_1/(b_1 + ...)) with h = 3, a_n = -((n+1)*(2*n+1)), b_n = 3*(n+2). -/
noncomputable def ramanujanCF : GenContFract ℝ where
  h := 3
  s := Stream'.Seq.ofStream fun n : ℕ =>
    ⟨-(((n : ℝ) + 1) * (2 * (n : ℝ) + 1)), 3 * ((n : ℝ) + 2)⟩

/-- The conjecture: the convergents of the continued fraction tend to 4/(3*Pi-8). -/
theorem main :
    Filter.Tendsto (fun n : ℕ => ramanujanCF.convs n) Filter.atTop
      (nhds (4 / (3 * Real.pi - 8))) := by
  sorry

end OMA.S_oeis_a309420
