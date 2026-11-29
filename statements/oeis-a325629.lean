import Mathlib

/-
# OEIS A325629

The floor of the number of n-dimensional degrees in an n-sphere.

The entry conjectures that the peak value occurs at n = 20626, near
64800 / π. The displayed terms and peak description do not define the
sequence for general n.
-/

namespace OMA.S_oeis_a325629

def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | 1 => 360
  | 2 => 41252
  | 3 => 3712766
  | 4 => 283634468
  | 5 => 19145326633
  | 6 => 1170076174384
  | 7 => 65816784809141
  | 8 => 3447793362911602
  | 9 => 169696079580805447
  | 10 => 7901760333122072321
  | 11 => 350023289756266797348
  | 12 => 14816864219294689084225
  | _ => 0

theorem main : a 13 = 0 := by
  sorry

end OMA.S_oeis_a325629
