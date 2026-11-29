import Mathlib

/-!
# OEIS A387852: termination of the base-n prime chain by removing or adding a digit

Source: https://oeis.org/A387852
Credit: Sudharsan Rajendiran

A387852(n) (offset 2) is the final prime of the following base-`n` process: start from `2`; at each
step, the next term is the smallest prime, not used before, obtained from the base-`n` expansion of the
current term by removing one digit or inserting one digit `0..n-1` anywhere. The process stops when no
such prime exists (A389926 gives the length). The entry conjectures that the sequence of primes in
base `n` terminates for all `n`. We state this conjecture for every base `n ≥ 2`.

Conventions: a number is represented by `Nat.digits n` (little-endian); a removal is
`List.eraseIdx` and an insertion is `List.insertIdx`, read back with `Nat.ofDigits n`, so leading zeros
left after removing the leading digit disappear (as in the OEIS program). Removing the only digit gives
`0`, which is not prime. The process terminates iff there is a finite list `l` starting at `2` in which
each term after the first is the least admissible prime for its predecessor (not among the earlier
terms), and the last term has no admissible prime.
-/

namespace OMA.S_oeis_a387852

/-- The numbers obtained from `m` by removing or inserting one base-`b` digit. -/
def nbrs (b m : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.digits b m).length).image fun i =>
      Nat.ofDigits b ((Nat.digits b m).eraseIdx i)) ∪
    ((Finset.range ((Nat.digits b m).length + 1) ×ˢ Finset.range b).image fun p =>
      Nat.ofDigits b ((Nat.digits b m).insertIdx p.1 p.2))

/-- The admissible next terms after `m`: primes among `nbrs b m` not in the list `used`. -/
def cand (b : ℕ) (used : List ℕ) (m : ℕ) : Finset ℕ :=
  (nbrs b m).filter fun p => p.Prime ∧ p ∉ used

/-- The base-`b` process terminates: some finite run from `2` follows the rule and gets stuck. -/
def Terminates (b : ℕ) : Prop :=
  ∃ l : List ℕ, l.head? = some 2 ∧
    (∀ k, k + 1 < l.length →
      IsLeast (cand b (l.take (k + 1)) (l.getD k 0) : Set ℕ) (l.getD (k + 1) 0)) ∧
    ∀ x ∈ l.getLast?, cand b l x = ∅

theorem main : ∀ b : ℕ, 2 ≤ b → Terminates b := by
  sorry

end OMA.S_oeis_a387852
