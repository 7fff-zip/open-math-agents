import Mathlib

/-!
# OEIS A103670: smallest m such that A102730(m) = n

Source: https://oeis.org/A103670
Credit: @max-otc

Claim (Greathouse): a(n) exists for every n ≥ 1, and a(n) << n^n (read as big-O as n → ∞).
Conventions: A102730(m) is the number of k ≥ 0 such that the binary expansion of k! occurs as a contiguous block in the binary expansion of m!. Only k ≤ m can occur. This matches the data (f 0 = 1, f 1 = 2, f 2 = 3, f 6 = 5, f 7 = 6). a(n) is sInf of the set of such m, with offset 1.
Not stated here: Zumkeller's opposing conjecture that the sequence is finite.
-/

namespace OMA.S_oeis_a103670

/-- A102730: number of k with binary expansion of k! a contiguous block of that of m!. -/
def f (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter
    (fun k => (Nat.digits 2 (k.factorial)).IsInfix (Nat.digits 2 (m.factorial)))).card

/-- A103670: smallest m with f m = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | f m = n}

theorem main : (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, f m = n) ∧
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ n) := by
  sorry

end OMA.S_oeis_a103670
