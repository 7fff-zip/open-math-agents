import Mathlib

/-!
# OEIS A276770: runs of the map b -> c + b/c (c the largest proper divisor) until a prime

Source: https://oeis.org/A276770
Credit: Sudharsan Rajendiran

Set `b_0 = n`; if `b_0` is prime, stop; else set `c_0` = the largest divisor of `n` other than `n`
and `b_1 = c_0 + b_0/c_0`, and repeat with `b_1`.
A276770(n) is the number of runs (steps) until the algorithm stops. The entry conjectures that,
for large n, `Sum_{k=5..n} a(k) ~ n*log(n)/2`. The offset is 5 (a(4) is infinite, since 4 -> 2 + 2 = 4).

Conventions: for composite `b`, the largest divisor of `b` other than `b` is `b / b.minFac`, so
one step is `step b = b / b.minFac + b.minFac`; the stopping condition (as in the PARI program) is
`b <= 1 ∨ b.Prime`, and `a n` is the least number of steps after which it holds
(`sInf`, which is never empty for the indices used).
-/

namespace OMA.S_oeis_a276770

/-- One step of the algorithm: `b -> c + b/c` with `c = b / b.minFac` the largest proper divisor. -/
def step (b : ℕ) : ℕ := b / b.minFac + b.minFac

/-- The stopping condition. -/
def Stop (b : ℕ) : Prop := b ≤ 1 ∨ b.Prime

/-- A276770(n): the number of runs until the algorithm stops. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | Stop (step^[m] n)}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((∑ k ∈ Finset.Icc 5 n, a k : ℕ) : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.log n / 2) := by
  sorry

end OMA.S_oeis_a276770
