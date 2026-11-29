import Mathlib

/-!
# A289174: Fixed point of the mapping 00->0010, 01->100, 10->011, starting with 00.

Source: https://oeis.org/A289174
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a289174

/-- One left-to-right replacement pass. On an unmatched 11 the first
letter is copied and scanning continues at the second, as in the
StringReplace programs of A289174 and A289177. False denotes 0. -/
def substitute : List Bool → List Bool
  | false :: false :: w => [false, false, true, false] ++ substitute w
  | false :: true :: w => [true, false, false] ++ substitute w
  | true :: false :: w => [false, true, true] ++ substitute w
  | true :: true :: w => true :: substitute (true :: w)
  | w => w

def word (n : ℕ) : List Bool := substitute^[n] [false, false]

/-- A289177, offset zero, defines the lengths of the successive words of
this mapping from the seed 00. Source: https://oeis.org/A289177 -/
def a289177 (n : ℕ) : ℕ := (word n).length

theorem main : ∀ n : ℕ,
    (word n).count false + (word n).count true = a289177 n := by
  sorry

end OMA.S_oeis_a289174
