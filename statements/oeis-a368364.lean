import Mathlib

/-!
# OEIS A368364: comma sequences in base n that do not reach n^k

Source: https://oeis.org/A368364

Name (from the entry): a(n) = number of s with n^k-n^2 <= s <= n^k-1, k >= 3, such that a
comma sequence in base n with initial term s will not reach n^k.

Conjecture (comment in the entry; the entry was authored by N. J. A. Sloane, Jan 19 2024):
Conjectured to have g.f. (Sum_{n>=1} x^((n^2+3*n)/2)/(1-x^n) - x^2)/(1-x).
[Corrected by _N. J. A. Sloane_, May 14 2024]

The entry also states: a(n) is independent of k provided k >= 3.

Formalization notes.
* Comma sequences are as in E. Angelini, M. S. Branicky, G. Resta, N. J. A. Sloane and
  D. W. Wilson, The Comma Sequence: A Simple Sequence With Bizarre Properties, Fibonacci
  Quarterly 62:3 (2024), Section 2 (the paper cited in the entry): in base b >= 2 with initial
  term s >= 1, if the last base-b digit of a term t is d, the next term is the smallest number
  of the form t + d*b + e whose leading base-b digit is e (so 1 <= e <= b-1); if there is no such
  number, the sequence ends with t.
* leadDigit b z is the leading base-b digit of z >= 1. commaNext b x is the next term after x,
  or none when the sequence ends at x; it is found as the least admissible digit e.
  commaSeq b s j is the term with index j (counted from 0) of the comma sequence with initial
  term s, or none when the sequence ended before that index.
* Reaching n^k means having a term >= n^k (in Section 7 of the paper a sequence gets to safety
  at or beyond the next power of the base; the terms increase by less than n^2 at each step).
* A n k is the count in the name, for base n. The offset of the entry is 2, so the generating
  function is Sum_{n>=2} a(n) x^n, with zero coefficients of x^0 and x^1. The statement claims
  the identity for every k >= 3, which includes the claim that a(n) does not depend on k.
* The sum over n >= 1 is written with a zero summand at index 0 and is taken in the
  coefficientwise topology of power series; division by 1-x^n and by 1-x is multiplication by
  the inverse in Q[[x]].
-/

namespace OMA.S_oeis_a368364

open PowerSeries
open scoped PowerSeries.WithPiTopology Classical

/-- The leading base-b digit of z (for z >= 1 and b >= 2). -/
def leadDigit (b z : ℕ) : ℕ := z / b ^ Nat.log b z

/-- The digit y may follow the term x: the number x + b * (last digit of x) + y has leading
digit y. -/
def Admissible (b x y : ℕ) : Prop :=
  1 ≤ y ∧ y < b ∧ leadDigit b (x + b * (x % b) + y) = y

/-- The comma-successor of x in base b, or none if the comma sequence ends at x. -/
noncomputable def commaNext (b x : ℕ) : Option ℕ :=
  if h : ∃ y, Admissible b x y then some (x + b * (x % b) + Nat.find h) else none

/-- The comma sequence in base b with initial term s: commaSeq b s j is the term with
index j, or none if the sequence has already ended. -/
noncomputable def commaSeq (b s : ℕ) : ℕ → Option ℕ
  | 0 => some s
  | j + 1 => (commaSeq b s j).bind (commaNext b)

/-- The comma sequence in base b with initial term s has a term that is at least N. -/
def Reaches (b s N : ℕ) : Prop :=
  ∃ j x, commaSeq b s j = some x ∧ N ≤ x

/-- The number of s with b^k - b^2 <= s <= b^k - 1 whose comma sequence in base b
does not reach b^k. -/
noncomputable def A (b k : ℕ) : ℕ :=
  ((Finset.Icc (b ^ k - b ^ 2) (b ^ k - 1)).filter (fun s => ¬ Reaches b s (b ^ k))).card

/-- The summands x^((n^2+3n)/2)/(1-x^n) of the conjectured generating function, for n >= 1. -/
noncomputable def summand (n : ℕ) : PowerSeries ℚ :=
  if n = 0 then 0 else X ^ ((n ^ 2 + 3 * n) / 2) * (1 - X ^ n)⁻¹

/-- The conjectured generating function of A368364 (offset 2), for every k >= 3. -/
theorem main : ∀ k : ℕ, 3 ≤ k →
    PowerSeries.mk (fun n => if 2 ≤ n then (A n k : ℚ) else 0) =
      ((∑' n : ℕ, summand n) - X ^ 2) * (1 - X)⁻¹ := by
  sorry

end OMA.S_oeis_a368364
