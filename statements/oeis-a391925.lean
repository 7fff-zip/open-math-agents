import Mathlib.Data.Nat.Bitwise

/-!
# The five conjectured row subsequences in A391925
Source: https://oeis.org/A391925 (Antti Karttunen)
Credit: @NOELOO6

The five question marks in the source assert set identities for the
multipliers in rows 5, 15, 19, and 21, at the specific carryless factors
13, 19, 23, 29, and 61. The definitions of A115770, A115801, A115805,
A115774, and A115809 give the other side in each case. The array omits
the initial zero. Both sides of every equality also hold at zero.
The first two have earlier Lean proofs in A115770 and A115801.
-/
namespace OMA.S_oeis_a391925

def product (n i : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 0
    (fun b _ v => (if b then n else 0) ^^^ (2*v)) i

theorem main : ∀ i : ℕ,
    (product 11 i=7*i ↔ product 13 i=5*i) ∧
    (product 25 i=9*i ↔ product 19 i=15*i) ∧
    (product 29 i=13*i ↔ product 23 i=19*i) ∧
    (product 23 i=15*i ↔ product 29 i=21*i) ∧
    (product 49 i=17*i ↔ product 61 i=21*i) := by
  sorry

end OMA.S_oeis_a391925
