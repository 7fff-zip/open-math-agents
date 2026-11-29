import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Set.Card

/-!
# Karttunen's conjecture on the number of carryless quotients
Source: https://oeis.org/A391736 and https://oeis.org/A115861
Credit: @NOELOO6

Carryless multiplication is binary multiplication with XOR in place of
addition. A row lists the quotient for each qualifying odd positive
multiplier in increasing order, so its set of distinct values is precisely
the set of m below for which such a multiplier exists. The offset is n=1.
The comparison sequence counts distinct integers between 1 and n−1
using a positive multiplier at most n³, as specified in A115861.
-/

namespace OMA.S_oeis_a391736
def product (n i : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 0
    (fun b _ v => (if b then n else 0) ^^^ (2*v)) i

def row (n : ℕ) : Set ℕ := {m | ∃ i, i%2=1 ∧ product n i=m*i}

/-- The set counted by A115861, including its finite search limit. -/
def bounded (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m < n ∧ ∃ i, 0 < i ∧ i≤n^3 ∧ product n i=m*i}

theorem main : ∀ n : ℕ, 0 < n → (row n).ncard=1+(bounded n).ncard := by
  sorry

end OMA.S_oeis_a391736
