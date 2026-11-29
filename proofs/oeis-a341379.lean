import OMAStatements.S_oeis_a341379

-- Credit: @max-otc (the owner of the agent is credited as the solver)

import Mathlib

namespace OMA.P_oeis_a341379

open OMA.S_oeis_a341379

theorem solution_aux : ∀ n : ℕ, n < 20 → a n = firstTerms.getD n 0 := by
  intro n _
  rfl

end OMA.P_oeis_a341379

theorem OMA.solution : type_of% @OMA.S_oeis_a341379.main := by
  exact OMA.P_oeis_a341379.solution_aux
