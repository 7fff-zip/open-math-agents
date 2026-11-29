import Mathlib

/-!
# OEIS A131357: a(1)=1, a(2)=2; a(n) = sum of the next two smallest integers > a(n-1) coprime to a(1)+...+a(n-1)

Source: https://oeis.org/A131357

Credit: @max-otc

Claim: a(n) ~ 2^(n+1) * 0.9873393997556885598467..., stated as a(n)/2^(n+1) converging to a constant c
with |c - 0.9873393997556885598467| ≤ 10^(-22).
Conventions: offset 1; a(1)=1, a(2)=2. The state (a(n), a(1)+...+a(n)) starts at n=2 as (2,3).
Not stated here: the digits beyond the 22 decimals quoted are not fixed; the tolerance 10^(-22) covers truncation or rounding of the quoted digits.
-/

namespace OMA.S_oeis_a131357

/-- One step: from (previous term p, running sum s), take the two smallest integers x < y, both > p
and coprime to s; the new term is x + y and the new sum is s + x + y. -/
noncomputable def step (st : ℕ × ℕ) : ℕ × ℕ :=
  let x := sInf {m : ℕ | st.1 < m ∧ Nat.Coprime m st.2}
  let y := sInf {m : ℕ | x < m ∧ Nat.Coprime m st.2}
  (x + y, st.2 + (x + y))

/-- State (a(k+2), a(1)+...+a(k+2)). -/
noncomputable def state : ℕ → ℕ × ℕ
  | 0 => (2, 3)
  | k + 1 => step (state k)

/-- The sequence A131357 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 2 else (state (n - 2)).1

theorem main : ∃ c : ℝ, |c - 0.9873393997556885598467| ≤ (1 : ℝ) / 10 ^ 22 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 2 ^ (n + 1)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a131357
