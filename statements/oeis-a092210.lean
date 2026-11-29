import Mathlib

/-!
# OEIS A092210: base-2 Reverse and Add trajectories that do not join smaller ones

Source: https://oeis.org/A092210
Credit: Sudharsan Rajendiran

A092210 lists the positive integers n such that the trajectory of n under the Reverse and Add!
operation carried out in base 2 (presumably) does not join the trajectory of any m < n. The entry
conjectures that the base-2 trajectories of the listed terms do not join (based on the observation
that if trajectories of two integers < 12000 join, this happens within 93 steps, while trajectories
of any two listed terms do not join within 1000 steps). We state this for all 46 listed terms:
the trajectories of any two distinct listed terms have no common element.

Conventions: the Reverse and Add! map in base 2 is `R n = n + rev n`, where `rev n` reverses the
binary digits of n (`Nat.ofDigits 2 (Nat.digits 2 n).reverse`); the trajectory of s is
`{R^[i] s | i : ℕ}`, including s itself.
-/

namespace OMA.S_oeis_a092210

/-- Reverse and Add! in base 2. -/
def R (n : ℕ) : ℕ := n + Nat.ofDigits 2 (Nat.digits 2 n).reverse

/-- The terms of A092210 listed in the OEIS entry. -/
def terms : List ℕ :=
  [1, 16, 64, 74, 98, 107, 259, 266, 271, 275, 298, 398, 442, 454, 522, 794, 911, 1027,
    1046, 1057, 1066, 1070, 1073, 1076, 1081, 1082, 1085, 1115, 1274, 1422, 1562, 1570, 1967, 2070,
    2329, 3106, 3355, 3871, 4099, 4114, 4120, 4126, 4136, 4152, 4182, 4189]

theorem main :
    ∀ s ∈ terms, ∀ t ∈ terms, s ≠ t → ∀ i j : ℕ, R^[i] s ≠ R^[j] t := by
  sorry

end OMA.S_oeis_a092210
