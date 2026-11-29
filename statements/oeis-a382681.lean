import Mathlib

/-!
# OEIS A382681: numbers k (not multiples of 5) such that k*2^x always has a decimal digit 0

Source: https://oeis.org/A382681
Credit: Sudharsan Rajendiran

A382681 is, conjecturally, the list of numbers `k` that are not multiples of `5` such that for all
`x ≥ 0`, `k*2^x` has a `0` in its decimal expansion. Membership of each listed term is itself
conjectural (all terms up to `30175941` were tested up to `x = 10^6`); e.g. for `a(1) = 7501221` the
entry says: conjecturally, all further numbers of the form `7501221*2^x` also contain a `0`.

We state this conjecture for every term in the OEIS data: for each listed `k` and every `x ≥ 0`,
the decimal expansion of `k*2^x` contains the digit `0`.

Conventions: the decimal expansion is `Nat.digits 10` (for a positive number it has no leading
zeros, so `0 ∈ Nat.digits 10 m` means that `m` has a digit `0`).
-/

namespace OMA.S_oeis_a382681

/-- The terms of A382681 listed in the OEIS data. -/
def listed : Finset ℕ :=
  {7501221, 7508793, 10006109, 10625334, 12970254, 15002442, 15017586, 15685077, 17975049,
    20012218, 20752359, 21250668, 22500771, 23501007, 24625029, 24875024, 25033207, 25034183,
    25034771, 25940508, 29003907, 29057504, 29450021, 29590047, 29625044, 29850293, 30004884,
    30035172, 30175941}

theorem main : ∀ k ∈ listed, ∀ x : ℕ, 0 ∈ Nat.digits 10 (k * 2 ^ x) := by
  sorry

end OMA.S_oeis_a382681
