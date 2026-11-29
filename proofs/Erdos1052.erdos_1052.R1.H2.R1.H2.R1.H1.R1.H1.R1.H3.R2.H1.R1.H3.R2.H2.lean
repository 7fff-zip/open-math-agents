import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

private theorem incompatibleBinaryOrder {r : ℕ} (prime : r.Prime)
    (residue : r % 512 = 257) (order : 256 ∣ orderOf (2 : ZMod r)) : False := by
  letI : Fact (Nat.Prime r) := ⟨prime⟩
  have oddChar : ringChar (ZMod r) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have nonzero : (2 : ZMod r) ≠ 0 := Ring.two_ne_zero oddChar
  have square : IsSquare (2 : ZMod r) :=
    (ZMod.exists_sq_eq_two_iff (by omega : r ≠ 2)).2 (Or.inl (by omega))
  have euler := (FiniteField.isSquare_iff oddChar nonzero).mp square
  rw [ZMod.card] at euler
  have bound := order.trans (orderOf_dvd_of_pow_eq_one euler)
  omega

-- The residue class forces the order of two to have smaller 2-part than required.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R2.H2 := by
  intro r _ _ _ order _ residue
  refine ⟨0, ?_⟩
  intro n _ _ S repeats
  intros
  exact (incompatibleBinaryOrder ((repeats r).mp (by assumption)).1 residue order).elim
