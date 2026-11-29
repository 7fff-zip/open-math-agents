import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1

-- Step Erdos686.erdos_686.variants.square.R1.H2.R1.H1: hypothesis H1 of reduction Erdos686.erdos_686.variants.square.R1.H2.R1
-- Credit: @dogaozden

/-!
Explicit witness: `k = 2`, `n = s`, `m = 16s^3 + 72s^2 + 105s + 48`, by the polynomial identity
`(m + 1)(m + 2) = (16s^2 + 48s + 35)^2 (s + 1)(s + 2)`.
-/

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1.H1 := by
  intro N _ _ ⟨s, hs⟩
  have ha : 4 * (2 * s + 3) ^ 2 - 1 = 16 * s ^ 2 + 48 * s + 35 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [ha] at hs
  subst hs
  refine ⟨2, le_refl _, s, 16 * s ^ 3 + 72 * s ^ 2 + 105 * s + 48, by nlinarith [sq_nonneg s], ?_⟩
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]
  rw [Finset.prod_pair (by norm_num), Finset.prod_pair (by norm_num)]
  rw [eq_div_iff (by positivity)]
  push_cast
  ring
