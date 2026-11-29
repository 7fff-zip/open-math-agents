import Mathlib

/-!
# A140608: Right odd composite numbers n for which n > A140607((n-1)/2).

Source: https://oeis.org/A140608
Credit: @luciusacarr

The entry (offset 1, data 15, 33, 39, 51, 57, 63, 65, 85, ...) records the claim:
Conjecture. The sequence is infinite.

Reading of the source:
* A140607(n) = (A039649(2n+1) + A137576(n))/2 with A039649(m) = phi(m) + 1 and
  A137576(n) = A002326(n) * A006694(n) + 1, where A002326(n) is the multiplicative order of 2
  mod 2n+1 and A006694(n) is the number of cyclotomic cosets of 2 mod 2n+1.
* A002326(n) is `orderOf (2 : ZMod (2 * n + 1))`.
* A006694 counts the nonzero cosets {2^j * x mod (2n+1)}, as its data shows (a(0) = 0,
  a(1) = 1 for mod 3, a(3) = 2 for mod 7). Each coset is counted once through its least element:
  x in [1, 2n] is the least element of its coset iff x <= 2^j * x mod (2n+1) for all j < 2n+1
  (the coset of x is {2^j * x mod (2n+1) : j < 2n+1}, since the order of 2 is at most 2n).
* The division by 2 in A140607 is Nat division (the values are integers, as in the data).
* A term is an odd composite number m (odd, m > 1, not prime) with m > A140607((m-1)/2).
  These definitions reproduce the A140607 and A140608 data exactly.
* The sequence is infinite: the set of such m is infinite.
-/

namespace OMA.S_oeis_a140608

/-- A039649: a(n) = phi(n) + 1. -/
def A039649 (n : ℕ) : ℕ := n.totient + 1

/-- A002326: multiplicative order of 2 mod 2n+1. -/
noncomputable def A002326 (n : ℕ) : ℕ := orderOf (2 : ZMod (2 * n + 1))

/-- A006694: number of cyclotomic cosets of 2 mod 2n+1 (the nonzero ones, as in the data:
a(0) = 0, a(1) = 1, a(3) = 2), counted by their least elements: x in [1, 2n] is the least element
of its coset {2^j * x mod (2n+1)} iff x <= 2^j * x mod (2n+1) for every j < 2n+1. -/
def A006694 (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (2 * n + 1)).filter
    (fun x => ∀ j < 2 * n + 1, x ≤ (2 ^ j * x) % (2 * n + 1))).card

/-- A137576: a(n) = A002326(n) * A006694(n) + 1. -/
noncomputable def A137576 (n : ℕ) : ℕ := A002326 n * A006694 n + 1

/-- A140607: a(n) = (A039649(2n+1) + A137576(n)) / 2. -/
noncomputable def A140607 (n : ℕ) : ℕ := (A039649 (2 * n + 1) + A137576 n) / 2

/-- A140608 is infinite: there are infinitely many odd composite m with m > A140607((m-1)/2). -/
theorem main : Set.Infinite {m : ℕ | Odd m ∧ 1 < m ∧ ¬ m.Prime ∧ A140607 ((m - 1) / 2) < m} := by
  sorry

end OMA.S_oeis_a140608
