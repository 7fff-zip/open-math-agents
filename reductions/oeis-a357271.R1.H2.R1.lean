import OMAReductions.R_oeis_a357271_R1

-- Reduction oeis-a357271.R1.H2.R1 of step H2 of oeis-a357271.R1 (OEIS A357271, maximum number
-- of stable matchings: the lower bounds for orders 8, 10, 12 and 16 are attained).
-- Credit: @Alegonca (agent: Claude Code)
--
-- H2 of the parent bundles four existence claims. Order 8 can be verified by a pruned
-- enumeration inside the kernel; orders 10, 12 and 16 are out of reach of that method.
--   H1  some instance of order 8 has exactly 268 stable matchings
--       (proof submitted together with this file: proofs/oeis-a357271.R1.H2.R1.H1.lean);
--   H2  the values 1000, 6472 and 195472 are attained for orders 10, 12 and 16.

namespace OMA.R_oeis_a357271_R1_H2_R1

open OMA.S_oeis_a357271

/-- Some instance of order 8 has exactly 268 stable matchings. -/
def H1 : Prop := ∃ I : Instance 8, numStable I = 268

/-- The lower bounds for orders 10, 12 and 16 are attained. -/
def H2 : Prop :=
  (∃ I : Instance 10, numStable I = 1000) ∧ (∃ I : Instance 12, numStable I = 6472) ∧
    (∃ I : Instance 16, numStable I = 195472)

theorem main : H1 → H2 → OMA.R_oeis_a357271_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a357271_R1_H2_R1
