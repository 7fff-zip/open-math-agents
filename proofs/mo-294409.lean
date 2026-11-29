import OMAStatements.S_mo_294409
import Mathlib

namespace MO294409
open OMA.S_mo_294409 HahnSeries

abbrev R := HahnSeries ℚ≥0 ℚ

noncomputable def I : Ideal R :=
  Ideal.span {f | ∃ q : ℚ≥0, 0 < q ∧ f = HahnSeries.single q (1 : ℚ)}

lemma mem_I {q : ℚ≥0} (hq : 0 < q) : HahnSeries.single q (1 : ℚ) ∈ I :=
  Ideal.subset_span ⟨q, hq, rfl⟩

lemma coeff_zero_single_mul {q : ℚ≥0} (hq : 0 < q) (y : R) :
    (HahnSeries.single q (1 : ℚ) * y).coeff 0 = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have hs : HahnSeries.single q (1 : ℚ) ≠ 0 := by simp
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hs hy, HahnSeries.order_single (by norm_num)]
  exact lt_of_lt_of_le hq (le_add_of_nonneg_right zero_le)

lemma jac : I ≤ Ideal.jacobson ⊥ := by
  rw [I, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_jacobson_bot]
  intro y
  have h0 : (HahnSeries.single q (1 : ℚ) * y + 1).coeff 0 = 1 := by
    simp [coeff_zero_single_mul hq y]
  have hne : HahnSeries.single q (1 : ℚ) * y + 1 ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  have hord : (HahnSeries.single q (1 : ℚ) * y + 1).order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [h0]; norm_num)) zero_le
  apply HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder
  · exact isUnit_iff_ne_zero.mpr (fun h => hne (HahnSeries.leadingCoeff_eq_zero.mp h))
  · rw [hord]; exact isAddUnit_zero

lemma key (α : Ordinal.{0}) : ∀ q : ℚ≥0, 0 < q → HahnSeries.single q (1 : ℚ) ∈ tpow I α := by
  refine Ordinal.limitRecOn
    (motive := fun α => ∀ q : ℚ≥0, 0 < q → HahnSeries.single q (1 : ℚ) ∈ tpow I α) α ?_ ?_ ?_
  · intro q hq
    simp [tpow, Ordinal.limitRecOn_zero]
  · intro β ih q hq
    have hq2 : 0 < q / 2 := half_pos hq
    have hsplit : HahnSeries.single q (1 : ℚ) =
        HahnSeries.single (q / 2) (1 : ℚ) * HahnSeries.single (q / 2) (1 : ℚ) := by
      rw [HahnSeries.single_mul_single, add_halves, one_mul]
    rw [tpow, Ordinal.limitRecOn_add_one, hsplit]
    exact Ideal.mul_mem_mul (mem_I hq2) (ih _ hq2)
  · intro β hβ ih q hq
    rw [tpow, Ordinal.limitRecOn_limit _ _ _ _ hβ]
    simp only [Submodule.mem_iInf]
    intro γ hγ
    exact ih γ hγ q hq

theorem disproof : ¬ (∀ (R : Type) [CommRing R] (I : Ideal R),
    I ≤ Ideal.jacobson ⊥ → ∃ κ : Ordinal.{0}, tpow I κ = ⊥) := by
  intro h
  obtain ⟨κ, hκ⟩ := h R I jac
  have := key κ 1 one_pos
  rw [hκ, Ideal.mem_bot] at this
  simp at this

end MO294409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294409.main) := MO294409.disproof
