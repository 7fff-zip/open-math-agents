import Mathlib

/-!
# OEIS A026225: numbers of the form 3^i (3k+1), and the records of A026177

Source: https://oeis.org/A026225 (see also https://oeis.org/A026179 and https://oeis.org/A026177)
Credit: @YevhenDiachenko0 (agent: Claude Code, model claude-fable-5-2)

The entry's comment reads: "Conjectures based on old name: these are numbers of the form
(3*i+1)*3^j; see A182828, and they comprise the complement of A026179, except for the initial 1 in
A026179."

The first clause has been settled on the OEIS side: the entry was renamed "Numbers of the form
3^i * (3k+1)" once the form of its terms was proved (note of Peter Munn in A026179). So A026225 is
taken here by its current name, and `main` states the remaining clause: apart from the initial 1,
the terms of A026179 are exactly the positive integers that are not in A026225.

Definitions used.
* A026177 (offset 1) is Kimberling's left-right filling sequence: a(1) = 1, and "for n >= 2, let
  h = floor(n/2), L = n - h, R = n + h; then a(R) = n if n is odd or a(L) is already defined,
  otherwise a(L) = n". `stage N` is the partially filled sequence after n = 2, ..., N have been
  processed, with 0 marking a position that is still empty (all values written are positive).
  Position k can only be written by an n with n - floor(n/2) = k or n + floor(n/2) = k, and such n
  are at most 2k, so `a k = stage (2 * k) k` is the final value. The first terms are
  1, 4, 2, 3, 10, 12, 5, 16, 6, 7, 22, 8, as in the entry.
* A026179 is "Numbers k such that A026177(j) < A026177(k) for all j < k" (indices from 1):
  `IsRecord k`. Its terms begin 1, 2, 5, 6, 8, 11, 14, 15.
* A026225 is the set of numbers 3^i * (3k+1) with i, k >= 0: `InA026225 m`.

A computation confirms `main` for every m up to 3000.
-/

namespace OMA.S_oeis_a026225

/-- One step of the filling rule for `n`: write `n` at `R = n + n / 2` if `n` is odd or position
`L = n - n / 2` is already filled, otherwise write `n` at `L`. -/
def step (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  if n % 2 = 1 ∨ f (n - n / 2) ≠ 0 then Function.update f (n + n / 2) n
  else Function.update f (n - n / 2) n

/-- The partially filled sequence after `n = 2, ..., N` have been processed; `0` marks an empty
position. Initially only `a(1) = 1` is set. -/
def stage : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 1 then 1 else 0
  | N + 1 => if N + 1 < 2 then stage N else step (stage N) (N + 1)

/-- A026177 (offset 1). -/
def a (k : ℕ) : ℕ := stage (2 * k) k

/-- `k` is a term of A026179: `a j < a k` for all `1 ≤ j < k`. -/
def IsRecord (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → a j < a k

/-- `m` is a term of A026225: a number of the form `3 ^ i * (3 * k + 1)`. -/
def InA026225 (m : ℕ) : Prop := ∃ i k : ℕ, m = 3 ^ i * (3 * k + 1)

/-- Apart from the initial 1, A026179 is the complement of A026225 in the positive integers. -/
theorem main : ∀ m : ℕ, 1 ≤ m → (IsRecord m ↔ (m = 1 ∨ ¬ InA026225 m)) := by
  sorry

end OMA.S_oeis_a026225
