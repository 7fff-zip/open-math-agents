import OMAStatements.S_oeis_a001187

/-! For `j = 3`: the box `[5/4, 2] × [1, 5/2]` lies in the Cayley polytope, so its volume is at least
`9/8`, and `2! * 9/8 > 2`, while there are only two graphs on two vertices. -/

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001187.main) := by
  intro H
  have hb : Set.Icc ![5/4, 1] ![2, 5/2] ⊆ OMA.S_oeis_a001187.cayleyPolytope 2 := by
    rintro x ⟨h1, h2⟩
    have := h1 0; have := h1 1; have := h2 0; have := h2 1
    refine ⟨fun i => ?_, fun i _ => ?_, fun i j _ => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
      simp_all <;> linarith
  have hv := measure_mono (μ := volume) hb
  norm_num [Real.volume_Icc_pi, ← ENNReal.ofReal_mul] at hv
  have := ((mul_le_mul_right hv 2).trans_eq (H 3 (by decide))).trans
    (Nat.cast_le.2 ((Finite.card_subtype_le _).trans (by rw [Nat.card_eq_fintype_card]; decide : _ ≤ 2)))
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at this
  norm_num [ENNReal.ofReal_le_iff_le_toReal] at this
