import Mathlib

/-!
# Largest prime factor of Landau's function (OEIS A129759)

Source: https://oeis.org/A129759
Credit: @max-otc

Claim: a(n) is the largest prime factor of Landau's g(n) (A000793), offset 1. It states Nicolas's a(n) ~ sqrt(n log n), Grantham's a(n) <= 1.328 sqrt(n log n) for n > 4, and the Massias-Nicolas-Robin conjecture that a(n) <= c sqrt(n log n) for n > 4, where c = a(215)/sqrt(215 log 215) is the constant for which equality holds at n = 215.
Conventions: g(n) is the max lcm over partitions of n, and a(1) = 1 as in the data.
Not stated here: the decimal value 1.265... of c is not hard-coded; c is defined by the equality at n = 215.
-/

namespace OMA.S_oeis_a129759

/-- Landau's function: the largest lcm of the parts of a partition of n. -/
def landau (n : ℕ) : ℕ := Finset.univ.sup (fun p : Nat.Partition n => p.parts.lcm)

/-- Largest prime factor of Landau's function (with value 1 when g(n) = 1). -/
def a (n : ℕ) : ℕ :=
  if landau n = 1 then 1 else (Nat.primeFactors (landau n)).sup id

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) ∧
      (∀ n : ℕ, 4 < n → (a n : ℝ) ≤ 1.328 * Real.sqrt ((n : ℝ) * Real.log n)) ∧
      (∀ n : ℕ, 4 < n → (a n : ℝ) ≤
        ((a 215 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)) *
          Real.sqrt ((n : ℝ) * Real.log n)) := by
  sorry

end OMA.S_oeis_a129759
