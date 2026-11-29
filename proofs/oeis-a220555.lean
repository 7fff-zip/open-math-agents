import OMAStatements.S_oeis_a220555
import Mathlib

/-!
# A220555: the order bound fails for `n = 1`, `k = 5`

Take the `1 × 1` integer matrix `A = [2]`. Modulo `5` it is `[2]`, and `2⁴ = 16 ≡ 1 (mod 5)` while
`[2] ≠ [1]`, so `A` has finite order modulo `5` and that order is not `1`.

The only admissible `r` is `r = 1`, and `a220555 1 5` is the supremum over `N ∈ {0}` of the order of
`chebSMat 0 = 1`, which is `1`. The claim would give `order(A mod 5) ≤ 1`, contradicting the above.
-/

namespace OMA.S_oeis_a220555

/-- The matrix `[2]` modulo `5`. -/
abbrev M : Matrix (Fin 1) (Fin 1) (ZMod 5) := matMod 5 (fun _ _ => 2)

lemma M_pow_four : M ^ 4 = 1 := by decide

lemma M_ne_one : M ≠ 1 := by decide

/-- The bound on the right is the order of the identity matrix, `1`. -/
lemma bound_one : a220555 1 5 = 1 := by
  unfold a220555 danzerMatrix
  simp [chebSMat, matMod]

end OMA.S_oeis_a220555

open OMA.S_oeis_a220555 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a220555.main) := by
  intro h
  -- A = [2] has finite order modulo 5, since its fourth power is the identity
  have hfin : IsOfFinOrder M := isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, M_pow_four⟩
  obtain ⟨r, hr1, hr2, hle⟩ := h 1 5 le_rfl (by norm_num) (fun _ _ => 2) hfin.orderOf_pos
  -- the only choice is r = 1, where the bound is 1
  have hr : r = 1 := by omega
  rw [hr, bound_one] at hle
  change orderOf M ≤ 1 at hle
  -- order at most 1 would make M the identity
  have hpos := hfin.orderOf_pos
  have h1 : orderOf M = 1 := by omega
  exact M_ne_one (orderOf_eq_one_iff.mp h1)
