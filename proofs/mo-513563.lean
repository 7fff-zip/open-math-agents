import OMAStatements.S_mo_513563
import Mathlib

/-!
Disproof at the edge case `m = 1`, `a = 1`, `x = 1`. There the only weight in `avg 1 1 1` is
`(1 - 1)^1 = 0`. With Lean's `0 / 0 = 0` this gives `avg 1 1 1 = 0`, and `avg 1 0 1 = log 1 = 0`.
So the right-hand side is `0`, while the left-hand side is `log (1/1 + 1) = log 2 > 0`.

(The genuine limit `a → 1` of `avg 1 a x = log (1 - a)` is `-∞`. The inequality fails only
because of the convention at this degenerate point; for `m ≥ 2` the denominator is positive.)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513563.main) := by
  intro h
  have h1 := h 1 1 1 le_rfl (by norm_num) le_rfl (by norm_num)
  simp [OMA.S_mo_513563.avg] at h1
  norm_num at h1
  have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith
