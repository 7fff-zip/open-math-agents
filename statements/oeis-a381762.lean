import Mathlib

/-!
# OEIS A381762: Finitely many records of odd-term reciprocal sums along Collatz trajectories

Source: https://oeis.org/A381762

Reaching 1 ends the orbit after that term has been counted. The
sum is taken in the extended nonnegative reals so it is also defined
for an infinite trajectory.
-/

namespace OMA.S_oeis_a381762

def step (x : ℕ) : ℕ :=
  if x ≤ 1 then 0 else if Even x then x / 2 else 3 * x + 1

noncomputable def reciprocalSum (start : ℕ) : ENNReal :=
  ∑' t : ℕ, let value := (step^[t]) start
    if Odd value then (value : ENNReal)⁻¹ else 0

theorem main :
    {n : ℕ | 0 < n ∧ ∀ k : ℕ, 0 < k → k < n → reciprocalSum k < reciprocalSum n}.Finite := by
  sorry

end OMA.S_oeis_a381762
