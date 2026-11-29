import Mathlib

/-!
# A014153: Expansion of 1/((1-x)^2*Product_{k>=1} (1-x^k)).

Source: https://oeis.org/A014153
Credit: @luciusacarr

The entry records the conjecture: let t(n, k) = Sum_{i = 0..k} Sum_{j = 0..n}
s(n, j)*C(i, j)*p(k - n - i), where s(n, j) are Stirling numbers of the first kind, C(i, j) are
the number of compositions of i distinct objects into j parts, and p is the integer partition
function. Then a(k) = t(2, k+2) (conjectured). The formula for t(n, k) is the same as at A126442
except that there the Stirling numbers are of the second kind.

Reading of the source:
* a(n) (offset 0, data 1, 3, 7, 14, 26, ...) is the coefficient of x^n in
  1/((1-x)^2 * Product_{k>=1} (1-x^k)), computed in Q[[x]]; the factors with k > n do not affect
  this coefficient, so the product is taken over k = 1..n.
* p(m) is the number of partitions of m (Nat.Partition), and p(m) = 0 for m < 0 (the sum over
  i = 0..k reaches negative arguments).
* s(n, j) are the (signed) Stirling numbers of the first kind, s(n, j) = (-1)^(n-j) times the
  unsigned ones (Nat.stirlingFirst); s(2, 0), s(2, 1), s(2, 2) = 0, -1, 1.
* C(i, j) is taken from the referenced A126442, whose derivation distributes i identical zeros
  into the j distinct blocks of a set partition and whose Mathematica program uses
  Binomial[i + j - 1, i]: C(i, j) = multichoose j i = binomial(i + j - 1, i) (so C(0, 0) = 1 and
  C(i, 0) = 0 for i > 0).
* Index shift: with these readings t(2, k+2) = 0, 1, 3, 7, 14, 26, ... for k = 0, 1, 2, ..., which
  is the data of A014153 shifted by one place (a(0) = 1 /= 0 = t(2, 2)): the identity holds with
  the terms of A014153 numbered from 1, i.e. a(k) = t(2, k+3) for the offset-0 sequence. This
  shifted identity is the one formalized, for every k >= 0, in Q.
-/

namespace OMA.S_oeis_a014153

open PowerSeries

/-- The partition function `p(m)`, extended by `0` to negative arguments. -/
def p (m : ℤ) : ℤ := if m < 0 then 0 else (Fintype.card (Nat.Partition m.toNat) : ℤ)

/-- A014153: coefficient of `x^n` in `1/((1-x)^2 * Product_{k>=1} (1-x^k))`; the factors with
`k > n` do not affect this coefficient, so the product is taken over `k = 1..n`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (((1 - X) ^ 2 * ∏ k ∈ Finset.range n, (1 - X ^ (k + 1)) : ℚ⟦X⟧)⁻¹)

/-- Signed Stirling numbers of the first kind. -/
def s (n j : ℕ) : ℤ := (-1) ^ (n - j) * (Nat.stirlingFirst n j : ℤ)

/-- `C(i, j)`: the number of ways to put `i` identical objects into `j` distinct parts. -/
def C (i j : ℕ) : ℤ := (Nat.multichoose j i : ℤ)

/-- `t(n, k) = Sum_{i=0..k} Sum_{j=0..n} s(n,j) C(i,j) p(k-n-i)`. -/
def t (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
    s n j * C i j * p ((k : ℤ) - n - i)

theorem main : ∀ k : ℕ, a k = (t 2 (k + 3) : ℚ) := by
  sorry

end OMA.S_oeis_a014153
