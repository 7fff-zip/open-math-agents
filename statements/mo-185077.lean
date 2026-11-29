import Mathlib

/-!
A family with distinct subset sums is called dissociated, as identified in
the source comments. For independent uniform draws from a finite set P of
rationals, divide the count below by |P|^n to obtain a probability bound.
Integer-valued draws are included. The initial list can be any dissociated seed.
Source: https://mathoverflow.net/q/185077
-/

namespace OMA.S_mo_185077

def sums (xs : List ℚ) : List ℚ := xs.sublists'.map List.sum

def goodDraws (P : Finset ℚ) (xs : List ℚ) : ℕ → ℕ
  | 0 => if (sums xs).Nodup then 1 else 0
  | n+1 => ∑ x ∈ P, goodDraws P (x::xs) n

theorem main : ∀ (P : Finset ℚ) (n : ℕ) (xs : List ℚ), (sums xs).Nodup →
    ∏ j ∈ Finset.range n, (P.card - 4^(xs.length+j)) ≤ goodDraws P xs n := by sorry

end OMA.S_mo_185077
