import OMAStatements.S_oeis_a289174

open OMA.S_oeis_a289174

private theorem count_letters (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289174.main := by
  intro n
  exact count_letters (word n)
