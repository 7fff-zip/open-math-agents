import Mathlib

/-! # Row widths in Kagey’s prime-divisor descent

Michael De Vlieger recorded the counterexample at 57 in OEIS A334238
in April 2020. That entry also asks whether a row above 710 has more
than two peaks. Here row 1467 has three.
-/

namespace OMA.S_oeis_a334184

/-- Values reachable after exactly k prime-divisor moves from n. -/
def level (n : Nat) : Nat → Finset Nat
  | 0 => {n}
  | k+1 => (level n k).biUnion (fun x => x.primeFactors.image (fun p => x-x/p))

def width (n k : Nat) := (level n k).card

/-- The finite row is extended by zeros after its last nonempty level. -/
def unimodal (n : Nat) : Prop :=
  ∃ peak : Nat, (∀ i < peak, width n i ≤ width n (i+1)) ∧
    (∀ i ≥ peak, width n (i+1) ≤ width n i)

theorem main : ∀ n : Nat, 0 < n → unimodal n := by
  sorry

end OMA.S_oeis_a334184
