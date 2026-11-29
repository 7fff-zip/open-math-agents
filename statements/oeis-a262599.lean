import Mathlib

/-!
# A262599: Lexicographically earliest sequence of distinct terms such that, for any n > 0, phi(a(n)) = phi(n) (where phi denotes the Euler totient function), and a(n) > n if possible.

Source: https://oeis.org/A262599
Credit: @sobrien032

Definition (Paul Tek, 2015, offset 1): At each positive index `n`, consider the positive
integers with the same Euler totient as `n` that have not occurred at an earlier positive
index. Take the least such integer greater than `n` if one exists. Otherwise take the
least available integer with that totient. This is the stepwise reading of the entry's
lexicographic rule, consistent with its example `7 → 9 → 14 → 18 → 7` at totient 6.
Lean uses `Nat.totient` for the Euler totient. The total definition gives 0 at index 0
and has a default of 0 for an empty candidate set. A positive index always has a
candidate, since among the positive indices at most `n` with totient `phi(n)`, only the
earlier ones could already have used one of those candidates.

Carmichael's totient function conjecture says that for every positive integer `n`
there exists a different positive integer with the same Euler totient. A fixed point
is a positive index `n` with `a n = n`.

"If Carmichael's totient function conjecture is true, then this sequence has no fixed point."

The entry also records the permutation, inverse and orbit-length properties of the
sequence.
-/

namespace OMA.S_oeis_a262599

/-- The positive candidates of totient `phi(n)` unused at earlier positive indices. -/
def Eligible (n : ℕ) (earlier : Fin n → ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m.totient = n.totient ∧ ∀ i : Fin n, 0 < (i : ℕ) → earlier i ≠ m

open Classical in
/-- Choose the least eligible candidate above the index if possible, and otherwise
the least eligible candidate, with default 0 for an empty candidate set. -/
noncomputable def chooseTerm (n : ℕ) (earlier : Fin n → ℕ) : ℕ :=
  if h : ∃ m, n < m ∧ Eligible n earlier m then Nat.find h
  else if h : ∃ m, Eligible n earlier m then Nat.find h
  else 0

/-- The sequence A262599, with its first term at index 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else chooseTerm n (fun i : Fin n => a (i : ℕ))
termination_by n
decreasing_by exact i.isLt

/-- Every positive integer has a distinct positive integer with the same totient. -/
def CarmichaelTotientConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ m.totient = n.totient

/-- Under Carmichael's totient function conjecture, A262599 has no fixed point. -/
theorem main : CarmichaelTotientConjecture → ∀ n : ℕ, 0 < n → a n ≠ n := by
  sorry

end OMA.S_oeis_a262599
