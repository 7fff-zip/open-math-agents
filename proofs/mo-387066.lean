import OMAStatements.S_mo_387066
import Mathlib

open OMA.S_mo_387066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387066.main) := by
  intro h
  obtain ⟨g, _, hg⟩ := h (fun x => x ^ 2 + 2)
    (fun x _ => (analyticAt_id.pow 2).add analyticAt_const)
    (fun x => by nlinarith [sq_nonneg (x - 1)])
  have hpos (x : ℝ) : 0 ≤ g x := by
    have he := hg (x - 1)
    rw [sub_add_cancel] at he
    nlinarith [sq_nonneg (g (x - 1))]
  have bound (n : ℕ) : g (-(n : ℝ)) + n ≤ g 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := hg (-((n : ℝ) + 1))
      rw [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring] at he
      push_cast
      nlinarith [sq_nonneg (g (-((n : ℝ) + 1)) - 1)]
  obtain ⟨n, hn⟩ := exists_nat_gt (g 0)
  linarith [bound n, hpos (-(n : ℝ))]
