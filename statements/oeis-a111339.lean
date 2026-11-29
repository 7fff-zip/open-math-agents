import Mathlib

/-!
# A111339: the numbers that do not appear in A006509

Source: https://oeis.org/A111339

The entry reads `Conjectured to be the numbers that do not appear in A006509`, with the comment of
N. J. A. Sloane (Mar 06 2024) `There is no known proof that any of these terms is missing from
A006509`, and (Robert C. Lyons, Mar 06 2024) the remark that `5` does not appear in the first
`10^8` terms of A006509.

This file states the sharp half of that conjecture over the entry's own data: none of the numbers
listed in A111339 occurs anywhere in Cald's sequence.  The other half -- that every positive integer
not listed does occur -- is the companion claim of A111338 and is not stated here.

`A006509` (offset 1) is transcribed from the program printed in its entry: start with `a(1) = 1`;
given `a(n) = x` and the `n`-th prime `q`, the next term is `x - q` when that is positive and has not
occurred yet, otherwise `x + q` when that has not occurred yet, otherwise `0` (a value is new when it
differs from every earlier term, so `0` may repeat and nothing else does).

Checked out of band (Python, mirroring the definition below step by step): the definition reproduces
all 10 000 terms of the b-file of A006509, and none of the 68 numbers listed here occurs among the
first 10^6 terms of the sequence.

Credit: @trnorga
-/

namespace OMA.S_oeis_a111339

/-- `p k` is the `(k+1)`-st prime, 0-indexed: `p 0 = 2`. -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- One step of Cald's sequence, on the state `(current value, values seen so far, index of the next
prime)`. -/
noncomputable def step (st : ℕ × Finset ℕ × ℕ) : ℕ × Finset ℕ × ℕ :=
  let x := st.1
  let seen := st.2.1
  let q := p st.2.2
  if x > q ∧ x - q ∉ seen then (x - q, insert (x - q) seen, st.2.2 + 1)
  else if x + q ∉ seen then (x + q, insert (x + q) seen, st.2.2 + 1)
  else (0, insert 0 seen, st.2.2 + 1)

/-- OEIS A006509 (offset 1), Cald's sequence: `cald 1 = 1`, `cald 2 = 3`, `cald 3 = 6`, ... -/
noncomputable def cald (n : ℕ) : ℕ := ((step^[n - 1]) (1, {1}, 0)).1

/-- The numbers listed in OEIS A111339. -/
def listed : Finset ℕ :=
  {5, 7, 8, 9, 10, 13, 14, 17, 20, 21, 22, 23, 25, 27, 28, 30, 31, 33, 37, 39, 40, 41, 42,
   43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 64, 65, 66, 69, 72, 74, 75,
   78, 79, 82, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 101, 102, 103, 104, 105,
   107, 108, 109}

/-- A111339: none of the numbers conjectured in A111339 to be missing from A006509 occurs in it. -/
theorem main : ∀ m ∈ listed, ∀ k : ℕ, 1 ≤ k → cald k ≠ m := by
  sorry

end OMA.S_oeis_a111339
