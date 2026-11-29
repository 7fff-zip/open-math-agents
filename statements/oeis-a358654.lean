import Mathlib

/-!
# A358654: a(n) = A025480(A353654(n+1) - 1)

Source: https://oeis.org/A358654

Name (from the entry): a(n) = A025480(A353654(n+1) - 1).

Conjecture (from the comment section of the entry, Mikhail Kurkov, Nov 25 2022):
Conjecture: A247648(n) with rewrite 1 -> 1, 01 -> 0 applied to binary expansion is the same
as a(n).

Definitions of the sequences involved (from their OEIS names):
* A025480: a(2n) = n, a(2n+1) = a(n) (offset 0).
* A353654: Numbers whose binary expansion has the same number of trailing 0 bits as other 0
  bits (offset 1, data 1, 3, 7, 10, 15, 22, ...).
* A247648: Numbers whose binary expansion begins and ends with 1 and does not contain two
  adjacent zeros (offset 1, data 1, 3, 5, 7, 11, 13, ...).

Formalization notes.
* `bits k` is the binary expansion of k, most significant bit first (the reverse of
  `Nat.digits 2 k`); for k = 0 it is empty.
* `trailingZeros k` is the number of 0 bits at the end of the binary expansion (the length of
  the initial run of zeros of `Nat.digits 2 k`, which lists the bits least significant first);
  `otherZeros k` is the number of the remaining 0 bits (the subtraction is exact). A353654
  consists of the positive k with `trailingZeros k = otherZeros k`, and its n-th term (offset 1)
  is `Nat.nth` of this predicate at n - 1. Hence A353654(n+1) is `Nat.nth isA353654 n`.
* A247648 consists of the k whose binary expansion has first and last element 1 and has no
  contiguous sublist [0, 0]; its n-th term (offset 1) is `Nat.nth isA247648 (n - 1)`.
* The rewrite 1 -> 1, 01 -> 0 is applied to the binary expansion read from the most
  significant bit, as a left-to-right parse into the blocks 1 and 01 (for terms of A247648
  this parse always succeeds, since every 0 is followed by a 1 and the last bit is 1; the
  function `rewrite` returns the empty list on input it cannot parse, which never happens for
  these inputs). The resulting bit string is read back as a binary number by `Nat.ofDigits 2`
  applied to its reverse.
* a(n) has offset 0 and A247648 has offset 1, so the conjecture is asserted for all n >= 1
  (A247648(0) does not exist; a(0) = 0 is not covered by the conjecture).
-/

namespace OMA.S_oeis_a358654

/-- A025480: a(2n) = n, a(2n+1) = a(n). -/
def A025480 (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then n / 2 else A025480 (n / 2)
decreasing_by omega

/-- The binary expansion of k, most significant bit first. -/
def bits (k : ℕ) : List ℕ := (Nat.digits 2 k).reverse

/-- The number of trailing 0 bits of the binary expansion of k. -/
def trailingZeros (k : ℕ) : ℕ := ((Nat.digits 2 k).takeWhile (fun d => d = 0)).length

/-- The number of the other (non-trailing) 0 bits of the binary expansion of k. -/
def otherZeros (k : ℕ) : ℕ := (bits k).count 0 - trailingZeros k

/-- Membership in A353654. -/
def isA353654 (k : ℕ) : Prop := 0 < k ∧ trailingZeros k = otherZeros k

/-- a(n) = A025480(A353654(n+1) - 1). -/
noncomputable def a (n : ℕ) : ℕ := A025480 (Nat.nth isA353654 n - 1)

/-- Membership in A247648. -/
def isA247648 (k : ℕ) : Prop :=
  (bits k).head? = some 1 ∧ (bits k).getLast? = some 1 ∧ ¬ [0, 0] <:+: bits k

/-- A247648(n), offset 1. -/
noncomputable def A247648 (n : ℕ) : ℕ := Nat.nth isA247648 (n - 1)

/-- The rewrite 1 -> 1, 01 -> 0 on a bit string read from the most significant bit. -/
def rewrite : List ℕ → List ℕ
  | 1 :: t => 1 :: rewrite t
  | 0 :: 1 :: t => 0 :: rewrite t
  | _ => []

/-- The number whose binary expansion is the rewrite of the binary expansion of k. -/
def rewriteNat (k : ℕ) : ℕ := Nat.ofDigits 2 (rewrite (bits k)).reverse

theorem main : ∀ n : ℕ, 1 ≤ n → rewriteNat (A247648 n) = a n := by
  sorry

end OMA.S_oeis_a358654
