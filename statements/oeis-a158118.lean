import Mathlib

/-!
# OEIS A158118: signed sums of cubes equal to zero

Source: https://oeis.org/A158118
Credit: Sudharsan Rajendiran

A158118(n) is the number of choices of signs with `+-1 +- 2^3 +- 3^3 +- ... +- n^3 = 0` (offset 1).
The entry gives the asymptotic formula `a(n) = 2^n sqrt(14/(Pi n^7)) (1 + o(1))` as `n -> infinity`
with `n = -1 or 0 (mod 4)` (for the other residues `a(n) = 0`); as noted in the entry (Jonathan
Sondow, Nov 2013), this asymptotic formula is a conjecture of Andrica and Ionascu.

Conventions: a choice of signs is `ε : Fin n → ℤ` with every `ε i ∈ {1, -1}`, the term with index
`i` being `ε i * (i + 1)^3`. The asymptotic is `Asymptotics.IsEquivalent` along the filter
`Filter.atTop ⊓ Filter.principal {n | n % 4 = 0 ∨ n % 4 = 3}` (large `n` congruent to 0 or -1 mod 4),
for real-valued functions of `n : ℕ`.
-/

namespace OMA.S_oeis_a158118

/-- A158118(n): the number of sign choices with `Sum_{i=1..n} ±i^3 = 0`. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => ({1, -1} : Finset ℤ)).filter
    (fun ε => ∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ 3 = 0)).card

theorem main :
    Asymptotics.IsEquivalent
      (Filter.atTop ⊓ Filter.principal {n : ℕ | n % 4 = 0 ∨ n % 4 = 3})
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ n * Real.sqrt (14 / (Real.pi * (n : ℝ) ^ 7))) := by
  sorry

end OMA.S_oeis_a158118
