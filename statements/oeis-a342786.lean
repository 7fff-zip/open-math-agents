import Mathlib

/-!
# A342786: a(n) = position in A342753 of the base-2 representation of n.

Source: https://oeis.org/A342786
Credit: @xor2k

Clark Kimberling (May 08 2021), in the comments of A342786:
  Conjecture: (a(n)/3) is a permutation of the positive integers; see A342793.

Conventions:
* A342753 (Clark Kimberling, Apr 10 2021) is the concatenation of the words w(1), w(2), ... of
  the s-induced ordering of all 01-words, with s = A001651 (numbers not divisible by 3:
  1, 2, 4, 5, 7, ...) and t = A008585 restricted to positive terms (3, 6, 9, ...), the
  complement of s in the positive integers, as in the comments and the program of A342753.
  For n >= 1, s'(n) (resp. t'(n)) is the number of terms of s (resp. t) that are <= n - 1.
  Then w(1) = 0, w(t(1)) = w(3) = 1, and for the other n, w(n) = 0 w(s'(n)) if n is in s and
  w(n) = 1 w(t'(n)) if n is in t. Words are lists of digits 0/1, first letter first.
  The value `w 0 = []` is a junk value outside the definition (offset 1); it is never used by
  the recursion for n = 2 or n >= 4, since there s'(n) >= 1 and t'(n) >= 1 where used.
* a(n) for n >= 1 is the position of the binary representation of n (most significant digit
  first) in the list w(1), w(2), ...: the least m >= 1 with w(m) = that word.
* The conjecture is stated with the entry's offset 1: n |-> a(n)/3 is a bijection from the
  positive integers onto the positive integers. Remark, not part of `main`: 3 divides a(n) for
  every n >= 1 (so the natural-number division by 3 is exact); it is proved as a lemma in the
  proof file. The cross-reference A342793 (said to be a(n)/3) is not used.

Numerical check: a Python copy of these definitions reproduces all 86 terms of the DATA of
A342753, and gives a(1..40) = 3, 6, 12, 9, 18, 21, 39, 15, 27, 33, 60, 30, 57, 66, 120, 24, 42,
51, 90, 45, 87, 99, 180, 48, 84, 102, 183, 93, 174, 201, 363, 36, 63, 78, 135, 69, 132, 150,
270, 72. Compared with DATA (59 terms): identical for n = 1..29. From n = 30 on the DATA differs
from the definition: it is the list of the a(n) with a(n) <= 200, in order of n, i.e. it
silently drops the terms a(n) > 200 (an artifact of the Mathematica program of A342753, which
searches only the first 200 words), e.g. a(30) = 201 and a(31) = 363 are missing and the 30th
DATA term 36 is a(32). The dropped indices n <= 80 are 30, 31, 39, 43, 45, 46, 47, 51, 53, 54,
55, 57, 58, 59, 60, 61, 62, 63, 67, 70, 71, 74, 75, 76, 77, 78, 79; the 59 DATA terms equal
exactly the first 59 values a(n) <= 200. This statement uses the definition in the name, not
the truncated DATA. (Same situation as the merged sibling statement oeis-a344162.)
-/

namespace OMA.S_oeis_a342786

/-- Membership in s = A001651: positive integers not divisible by 3. -/
def sMem (i : ℕ) : Prop := 1 ≤ i ∧ i % 3 ≠ 0

instance (i : ℕ) : Decidable (sMem i) := by unfold sMem; infer_instance

/-- Membership in t = A008585 (positive terms): positive multiples of 3. -/
def tMem (i : ℕ) : Prop := 1 ≤ i ∧ i % 3 = 0

instance (i : ℕ) : Decidable (tMem i) := by unfold tMem; infer_instance

/-- s'(n): the number of terms of s that are <= n - 1. -/
def sp (n : ℕ) : ℕ := ((Finset.range n).filter sMem).card

/-- t'(n): the number of terms of t that are <= n - 1. -/
def tp (n : ℕ) : ℕ := ((Finset.range n).filter tMem).card

/-- The s-induced ordering of all 01-words (A342753); `w 0 = []` is a junk value. -/
def w : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 =>
    if n + 2 = 3 then [1] else
    if sMem (n + 2) then 0 :: w (sp (n + 2)) else 1 :: w (tp (n + 2))
termination_by n => n
decreasing_by
  · unfold sp
    calc ((Finset.range (n + 2)).filter sMem).card
        ≤ ((Finset.range (n + 2)).erase 0).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range, sMem] at hi
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
      _ < n + 2 := by simp
  · unfold tp
    calc ((Finset.range (n + 2)).filter tMem).card
        ≤ ((Finset.range (n + 2)).erase 0).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range, tMem] at hi
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
      _ < n + 2 := by simp

/-- A342786 (offset 1): the position in A342753 of the base-2 representation of n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse}

/-- Kimberling's conjecture: a(n)/3 is a permutation of the positive integers. -/
theorem main : Set.BijOn (fun n => a n / 3) (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a342786
