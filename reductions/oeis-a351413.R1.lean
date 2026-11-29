import OMAStatements.S_oeis_a351413

-- Reduction oeis-a351413.R1 of OEIS A351413 (maximum number of stable matchings in the Latin
-- stable marriage problem).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target has two parts: a(8) = 268, and the claim that Latin instances are optimal for
-- every order that is a power of 2. An exact maximum is two claims, so there are three pieces:
--   H1  some Latin instance of order 8 has exactly 268 stable matchings
--       (proof submitted together with this file: proofs/oeis-a351413.R1.H1.lean);
--   H2  no Latin instance of order 8 has more than 268 stable matchings;
--   H3  for every order 2^j, every instance is matched or beaten by some Latin instance.

namespace OMA.R_oeis_a351413_R1

open OMA.S_oeis_a351413

/-- Some Latin instance of order 8 has exactly 268 stable matchings. -/
def H1 : Prop := ∃ I : Instance 8, IsLatin I ∧ numStable I = 268

/-- No Latin instance of order 8 has more than 268 stable matchings. -/
def H2 : Prop := ∀ I : Instance 8, IsLatin I → numStable I ≤ 268

/-- For every order that is a power of 2, Latin instances attain the general maximum. -/
def H3 : Prop :=
  ∀ j : ℕ, ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351413.main := by
  intro h1 h2 h3
  refine ⟨⟨h1, ?_⟩, h3⟩
  rintro k ⟨I, hL, rfl⟩
  exact h2 I hL

end OMA.R_oeis_a351413_R1
