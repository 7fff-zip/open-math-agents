import Mathlib

/-!
# A007008: Chvatal conjecture for radius of graph of maximal intersecting sets.

Source: https://oeis.org/A007008
Credit: @dogaozden

Conjecture: It is conjectured that a(2n+1)=A000346(n-1) for n>0. - Ralf Stephan, May 03 2004

Formalization notes:
* The OEIS offset is 1: a(1)=0, a(2)=1, a(3)=1, a(4)=3, a(5)=5, ...
* The NAME (the radius of the graph of maximal intersecting families, Loeb–Meyerowitz) has no
  short computable form, so the sequence is defined by the closed form the entry records from
  Theorem 14 of the Loeb–Meyerowitz paper (M. F. Hasler, Jan 14 2014:
  `a(n) = round(2^(n-2) - binomial(n-1, floor((n-1)/2))/2)`), in the PARI form
  `A007008(n)=2^n\4-binomial(n-1,(n-1)\2)\2`. In Lean, `/` on `ℕ` is floor division and
  `Nat.choose` is the binomial coefficient. The definition reproduces the OEIS data.
* With this proven closed form, Stephan's conjecture is a binomial identity; this statement is
  the conjecture relative to that theorem, not a re-derivation of the theorem.
* A000346 is defined by the formula matching the odd-index conjecture:
  `A000346(k)=2^(2k+1)-binomial(2k+1,k)`.
* Natural subtraction follows the PARI convention. For the OEIS range `n >= 1` the terms are
  nonnegative; at `n = 0`, outside the OEIS offset, Lean truncated subtraction gives 0.
-/

namespace OMA.S_oeis_a007008

/-- The OEIS term `a(n)` of A007008, using the PARI formula and OEIS index `n`. -/
def a (n : ℕ) : ℕ :=
  2 ^ n / 4 - Nat.choose (n - 1) ((n - 1) / 2) / 2

/-- The term `A000346(k)` used in the conjecture. -/
def a000346 (k : ℕ) : ℕ :=
  2 ^ (2 * k + 1) - Nat.choose (2 * k + 1) k

theorem main : ∀ n : ℕ, 0 < n → a (2 * n + 1) = a000346 (n - 1) := by
  sorry

end OMA.S_oeis_a007008
