import Mathlib

/-!
# A400974: Number of terms in the central 2-dense sublist of divisors of n, or 0 if such a sublist does not exist.

Source: https://oeis.org/A400974
Credit: @sobrien032

"Conjecture: a(n) = A001511(n) * A384230(n)."

All three sequences start at n = 1. A400974 uses the positive divisors of n in
increasing order. Its Mathematica program splits after an adjacent pair x < y
exactly when 2*x < y. Equivalently, x ends a block if there is no divisor in
(x, 2*x], and the number of block ends strictly before a divisor is its
zero-based block index. The last divisor always ends a block. If there are
2*k+1 blocks, the central block has index k. With an even number of blocks
the central block is absent and the count is zero.

A001511 is the exponent of 2 in 2*n, equivalently 1 + v₂(n).

A384230 counts the width-one subparts in the central part of the symmetric
representation of sigma(n), with count zero if there is no central part.
We use the divisor-event description of that representation. Write
n = 2^m * q with q odd. The width formula in A249223 has a rise at d
and a fall at 2^(m+1)*d when those indices occur before the diagonal.
Reflection reverses their order and swaps rises and falls. Its index
pairing sends d to 2^(m+1)*(q/d) and 2^(m+1)*d to q/d, giving a rise at
every odd divisor d and a fall at 2^(m+1)*d in the unfolded order. Each
rise starts one subpart, and each run of positive width is one part.
Thus the parts group the start indices of [d, 2^(m+1)*d) by overlap.
Successive odd starts x < y belong to one run exactly when
y < 2^(m+1)*x. Since y is odd and 2^(m+1)*x is even, the corresponding
weak inequality gives the same groups. Reflection reverses the parts, so
the central part exists exactly when the number of runs is odd and is
then their middle run. This uses the width formula of A249223 and the
subpart description of A279387, independently of A384230's observation
about odd terms of the central 2-dense sublist.

The two cross-references in A400974 about the positions of zeros and
positive terms are outside the quoted conjecture.
-/

namespace OMA.S_oeis_a400974

/-- The final entry of each maximal contiguous block with adjacent ratio at most `c`. -/
def blockEnds (s : Finset ℕ) (c : ℕ) : Finset ℕ :=
  s.filter fun x => ∀ y ∈ s, x < y → c * x < y

/-- The number of block ends strictly before an entry in the ordered set. -/
def blockIndex (s : Finset ℕ) (c x : ℕ) : ℕ :=
  ((blockEnds s c).filter fun y => y < x).card

/-- The middle block, with the empty set representing its absence. -/
def middleBlock (s : Finset ℕ) (c : ℕ) : Finset ℕ :=
  if Odd (blockEnds s c).card then
    s.filter fun x => blockIndex s c x = (blockEnds s c).card / 2
  else ∅

/-- A400974(n), the number of divisors in the central 2-dense sublist. -/
def a (n : ℕ) : ℕ := (middleBlock n.divisors 2).card

/-- A001511(n), the ruler function. -/
def A001511 (n : ℕ) : ℕ := n.factorization 2 + 1

/-- A384230(n), the number of subpart starts in the central run of the unfolded width. -/
def A384230 (n : ℕ) : ℕ :=
  (middleBlock (n.divisors.filter Odd) (2 ^ A001511 n)).card

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A001511 n * A384230 n := by
  sorry

end OMA.S_oeis_a400974
