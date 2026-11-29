import OMAStatements.S_oeis_a104934

-- Problem: A104934
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof: a, b and c satisfy the same linear recurrence x(n+2) = 3x(n+1) + 2x(n), so the
-- identity 2a(n) = b(n) + c(n-1) propagates from n = 1, 2 by two-step induction.

namespace OMA.A104934Proof
open OMA.S_oeis_a104934

theorem key : ∀ n : ℕ, 2 * a (n+1) = b (n+1) + c n ∧ 2 * a (n+2) = b (n+2) + c (n+1) := by
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := ih.1
    have h2 := ih.2
    have ea : a (m+3) = 3 * a (m+2) + 2 * a (m+1) := rfl
    have eb : b (m+3) = 3 * b (m+2) + 2 * b (m+1) := rfl
    have ec : c (m+2) = 3 * c (m+1) + 2 * c m := rfl
    show 2 * a (m+3) = b (m+3) + c (m+2)
    rw [ea, eb, ec]
    omega

end OMA.A104934Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a104934.main := by
  refine ⟨by decide, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using (OMA.A104934Proof.key m).1
