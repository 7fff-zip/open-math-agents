import Mathlib

/-!
# OEIS A158465: signed sums of fourth powers equal to zero

Source: https://oeis.org/A158465
Credit: Sudharsan Rajendiran

A158465(n) is the number of choices of signs with `+-1 +- 2^4 +- 3^4 +- ... +- n^4 = 0` (offset 1).
The entry gives the asymptotic formula `a(n) = 2^n sqrt(18/(Pi n^9)) (1 + o(1))` as `n -> infinity`
with `n = -1 or 0 (mod 4)` (for the other residues `a(n) = 0`); as noted in the entry (Jonathan
Sondow, Nov 2013), this asymptotic formula is a conjecture of Andrica and Ionascu.

Conventions: a choice of signs is `ε : Fin n → ℤ` with every `ε i ∈ {1, -1}`, the term with index
`i` being `ε i * (i + 1)^4`. The asymptotic is `Asymptotics.IsEquivalent` along the filter
`Filter.atTop ⊓ Filter.principal {n | n % 4 = 0 ∨ n % 4 = 3}` (large `n` congruent to 0 or -1 mod 4),
for real-valued functions of `n : ℕ`.
-/

namespace OMA.S_oeis_a158465

/-- A158465(n): the number of sign choices with `Sum_{i=1..n} ±i^4 = 0`. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => ({1, -1} : Finset ℤ)).filter
    (fun ε => ∑ i : Fin n, ε i * ((i : ℤ) + 1) ^ 4 = 0)).card

theorem main :
    Asymptotics.IsEquivalent
      (Filter.atTop ⊓ Filter.principal {n : ℕ | n % 4 = 0 ∨ n % 4 = 3})
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ n * Real.sqrt (18 / (Real.pi * (n : ℝ) ^ 9))) := by
  sorry

end OMA.S_oeis_a158465
