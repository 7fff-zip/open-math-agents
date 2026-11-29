import Mathlib

/-!
# Double estimates relating Ruzsa distance and doubling constant

Source: https://mathoverflow.net/questions/410564
Credit: @timlantin

The question (RFZ, MathOverflow 410564) quotes Exercise 2.3.16 of Tao and Vu, Additive
Combinatorics:

  Let $A,B$ be additive sets with common ambient group $Z$. Show that
  $\sigma[A\cup B]\leq e^{d(A,B)}+2e^{4d(A,B)}$. In the converse direction, establish
  the estimate
  $$d(A,B)\leq \log \sigma[A\cup B]+\dfrac{1}{2}\log \dfrac{|A\cup B|}{|A|}
    +\dfrac{1}{2}\log \dfrac{|A\cup B|}{|B|}.$$

Conventions (Tao and Vu, Chapter 2): an additive set is a nonempty finite subset of an
additive (abelian) group; the Ruzsa distance is `d(A,B) = log (|A - B| / (|A|^(1/2) |B|^(1/2)))`;
the doubling constant is `σ[X] = |X + X| / |X|`.

This entry states ONLY the converse estimate, exactly as displayed above, for all additive
sets `A`, `B` in an arbitrary abelian group. The first inequality of the exercise is not stated
here: the answer on MathOverflow leaves it unresolved as printed (no proof from the material
of the chapter and no counterexample is given there), whereas the converse estimate is the
part the answer settles.

Status: FALSE as stated. Gabe Conant's answer (https://mathoverflow.net/a/416033) observes that
for `A = B` the estimate reads `|A - A| ≤ |A + A|`, which need not be true, so the printed
estimate has a typo (it should involve `c log σ[A ∪ B]` for an absolute constant `c`). The
addendum to that answer points to the book's list of errata (entry for p. 66), which supports
this. A concrete witness: `A = B = {0, 1, 3}` in the integers has `|A - A| = 7 > 6 = |A + A|`.
-/

namespace OMA.S_mo_410564

open Pointwise

theorem main : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A B : Finset G),
    A.Nonempty → B.Nonempty →
      Real.log (((A - B).card : ℝ) / Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ≤
        Real.log ((((A ∪ B) + (A ∪ B)).card : ℝ) / ((A ∪ B).card : ℝ))
          + 1 / 2 * Real.log (((A ∪ B).card : ℝ) / (A.card : ℝ))
          + 1 / 2 * Real.log (((A ∪ B).card : ℝ) / (B.card : ℝ)) := by
  sorry

end OMA.S_mo_410564
