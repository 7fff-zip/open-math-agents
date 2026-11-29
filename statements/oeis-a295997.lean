import Mathlib

/-!
# A295997: least composite k with d^k = d (mod k) for every divisor d of n

Source: https://oeis.org/A295997
Credit: Robert Israel and Thomas Ordowski (conjecture, Feb 16 2018)

Conjecture (comment in A295997): all distinct terms of the sequence are A108574. (Max Alekseyev
remarks that this can be established computationally.)

Conventions:
* A295997 has offset 1: a(n), for n >= 1, is the least composite k (that is, 1 < k and k is not
  prime) such that d^k = d (mod k) for every divisor d of n. Such k exist (561 is a Carmichael
  number), so the least one is the infimum of the set of such k.
* A108574 (keywords fini, full) is the finite list of its 132 terms, written out below. It is
  described there as the range of A000790 (the primary pretenders).
* all distinct terms of the sequence are A108574 is read as: the set of values a(n), n >= 1, is
  exactly the set of terms of A108574.
-/

namespace OMA.S_oeis_a295997

/-- `k` is composite and `d ^ k = d (mod k)` for every divisor `d` of `n`. -/
def Good (n k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ ∀ d ∈ n.divisors, d ^ k ≡ d [MOD k]

/-- A295997: the least composite `k` such that `d ^ k = d (mod k)` for every divisor `d` of `n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | Good n k}

/-- The terms of A108574 (the full finite list). -/
def A108574 : List ℕ :=
  [4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33, 34, 38, 39, 46, 49, 51, 57, 58, 62, 65, 69, 74, 82,
   85, 86, 87, 91, 93, 94, 106, 111, 118, 121, 122, 123, 129, 133, 134, 141, 142, 145, 146, 158,
   159, 166, 169, 177, 178, 183, 185, 194, 201, 202, 205, 206, 213, 214, 217, 218, 219, 226, 237,
   249, 254, 259, 262, 265, 267, 274, 278, 289, 291, 298, 301, 302, 303, 305, 309, 314, 321, 326,
   327, 334, 339, 341, 346, 358, 361, 362, 365, 381, 382, 386, 393, 394, 398, 411, 417, 422, 427,
   445, 446, 447, 451, 453, 454, 458, 466, 469, 471, 478, 481, 482, 485, 489, 501, 502, 505, 511,
   514, 519, 526, 529, 537, 538, 542, 543, 545, 553, 554, 561]

/-- The conjecture: the distinct values of `a(n)`, `n >= 1`, are exactly the terms of A108574. -/
theorem main : {m : ℕ | ∃ n, 1 ≤ n ∧ a n = m} = {m : ℕ | m ∈ A108574} := by
  sorry

end OMA.S_oeis_a295997
