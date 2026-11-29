import Mathlib

/-! # Polygon arc loops and even gcd antidiagonals in OEIS A266685
-/

namespace OMA.S_oeis_a266685

/-- The arc centered at vertex v joins v-j to v+j.
Its oriented traversal adds 2j in the cyclic vertex group.
The cosets identify vertices on the same loop. -/
noncomputable def loops (N j : Nat) : Nat :=
  Nat.card (ZMod N ⧸ AddSubgroup.zmultiples ((2*j : Nat) : ZMod N))

def gcdAntidiagonal (r c : Nat) := Nat.gcd (r-c) c

theorem main : ∀ n k : Nat, k ≤ 2*n+1 → loops (2*n+3+k) (n+1)=gcdAntidiagonal (2*n+2) (k+1) := by
  sorry

end OMA.S_oeis_a266685
