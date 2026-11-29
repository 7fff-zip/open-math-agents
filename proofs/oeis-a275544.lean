import OMAStatements.S_oeis_a275544

open OMA.S_oeis_a275544

private def reflect : ℚ ↪ ℚ where
  toFun x := -x
  inj' := neg_injective

private theorem reflect_outcomes (i : ℕ) :
    (outcomes 1 i).map reflect = outcomes (-1) i := by
  induction i with
  | zero => simp [outcomes, reflect]
  | succ i ih =>
    have halve (x : ℚ) : reflect (x / 2) = reflect x / 2 := by
      change -(x / 2) = (-x) / 2
      ring
    have triple (x : ℚ) : reflect (3 * x + 1) = 3 * reflect x + (-1) := by
      change -(3 * x + 1) = 3 * (-x) + (-1)
      ring
    simp only [outcomes, ← ih, Finset.map_eq_image, Finset.image_union,
      Finset.image_image, Function.comp_def, halve, triple]

theorem OMA.solution : type_of% @OMA.S_oeis_a275544.main := by
  intro i
  change (outcomes 1 i).card = (outcomes (-1) i).card
  rw [← reflect_outcomes i, Finset.card_map]
