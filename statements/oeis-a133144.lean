import Mathlib

/-!
# OEIS A133144: trajectories of the powerback map

Source: https://oeis.org/A133144
Credit: Sudharsan Rajendiran

A133144(n) is the number of steps, starting with `n` and repeatedly applying the powerback map of
A133048, to the point where the next number would be one that has appeared before. Powerback(n)
(A133048) reverses the decimal expansion of `n`, drops any leading zeros, and applies the powertrain
map of A133500: if `abcd...` is the decimal expansion of a number, its powertrain is
`a^b * c^d * ...`, ending in an exponent or a base according as the number of digits is even or odd,
with `0^0 = 1` and powertrain(0) = 0. The entry conjectures that every number eventually reaches a
fixed point (A131571) or the cycle of length 2 given by `175 <-> 78125`; we state that conjecture.

Conventions: `Nat.digits 10 n` is little-endian, so the reversal of `n` (leading zeros dropped) is
`Nat.ofDigits 10 (Nat.digits 10 n).reverse`; Lean's `0 ^ 0 = 1` matches the entry.
-/

namespace OMA.S_oeis_a133144

/-- `train [a, b, c, d, ...] = a^b * c^d * ...`, a final unpaired digit being a factor. -/
def train : List ℕ → ℕ
  | [] => 1
  | [x] => x
  | u :: v :: ws => u ^ v * train ws

/-- The powertrain map (A133500), with powertrain(0) = 0. -/
def powertrain (n : ℕ) : ℕ :=
  if n = 0 then 0 else train (Nat.digits 10 n).reverse

/-- The decimal reversal of `n`, leading zeros dropped. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- The powerback map (A133048). -/
def powerback (n : ℕ) : ℕ := powertrain (rev n)

theorem main :
    ∀ n : ℕ, ∃ k : ℕ, powerback (powerback^[k] n) = powerback^[k] n ∨
      powerback^[k] n = 175 ∨ powerback^[k] n = 78125 := by
  sorry

end OMA.S_oeis_a133144
