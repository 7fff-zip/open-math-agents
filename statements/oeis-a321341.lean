import Mathlib

/-! # Two unbounded counterexamples to the Padovan merging conjecture

David Nacin constructed A321341 and A327035 and analyzed four-term
windows in J. Integer Sequences 26 (2023), Article 23.1.2.
-/

namespace OMA.S_oeis_a321341

/-- The minimum over the six sums uses different positions, so ties
are counted with their multiplicities. -/
def window (a b c d : Nat) : Prop :=
  max (max a b) (max c d) =
    min (min (a+b) (a+c)) (min (a+d) (min (b+c) (min (b+d) (c+d))))

def fourTerm (s : Nat → Nat) : Prop :=
  ∀ n, window (s n) (s (n+1)) (s (n+2)) (s (n+3))

/-- Every tail of a shifted multiple of the Padovan sequence
satisfies this recursion. -/
def padovanTail (s : Nat → Nat) : Prop :=
  ∃ N, ∀ n ≥ N, s (n+3)=s n+s (n+1)

def linearAt (k r : Nat) : Nat :=
  match r with
  | 0 | 2 => 3*k+1
  | 1 | 5 => 1
  | 3 | 4 => 3*k+2
  | _ => 3*k+3

def linear (n : Nat) := linearAt (n/8) (n%8)

def fibonacci (n : Nat) : Nat :=
  if n%3=2 then Nat.fib (n/3) else Nat.fib (n/3+1)

theorem main : fourTerm linear ∧ (∀ B, ∃ n, B < linear n) ∧ (∀ N, ∃ n ≥ N, linear n=1) ∧ ¬ padovanTail linear := by
  sorry

end OMA.S_oeis_a321341
