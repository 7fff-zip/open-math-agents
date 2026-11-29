import Mathlib

/-!
# OEIS A351336: odd pseudoprimes to base 3

Source: https://oeis.org/A351336
Credit: Sudharsan Rajendiran

A351336 lists the odd composite numbers `n` with `3^(n-1) = 1 (mod n)` (the composite terms of
A271116), in increasing order. Bill McEachen conjectured (Nov 24 2024) that
`a(n) ~ (a(n-1) + a(n-2))/2`.

Conventions: `Nat.nth P k` is the `(k+1)`-st term, i.e. `a(k+1)` with the OEIS offset 1, so the
conjecture reads `nth P (k+2) ~ (nth P (k+1) + nth P k)/2` as `k -> infinity`, stated with
`Asymptotics.IsEquivalent` over `ℝ`.
-/

namespace OMA.S_oeis_a351336

/-- Odd pseudoprimes to base 3: odd composite `n` with `3^(n-1) = 1 (mod n)`. -/
def P (n : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ 3 ^ (n - 1) % n = 1

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ => (Nat.nth P (k + 2) : ℝ))
      (fun k : ℕ => ((Nat.nth P (k + 1) : ℝ) + (Nat.nth P k : ℝ)) / 2) := by
  sorry

end OMA.S_oeis_a351336
