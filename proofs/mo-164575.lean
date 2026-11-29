import OMAStatements.S_mo_164575
import Mathlib

open OMA.S_mo_164575 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_164575.main := by
  constructor
  · intro n A d L h
    let C := A + diagonal (fun i => (d i : ℂ))
    let Z := C.charpoly.roots
    have hz : Z.card = n := by
      dsimp [Z]
      rw [← (IsAlgClosed.splits C.charpoly).natDegree_eq_card_roots]
      simp
    have hs := Multiset.sum_le_card_nsmul (Z.map Complex.re) L (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      exact h z hz)
    have ht : (Z.map Complex.re).sum = C.trace.re := by
      rw [C.trace_eq_sum_roots_charpoly]
      exact (map_multiset_sum Complex.reAddGroupHom Z).symm
    rw [ht, Multiset.card_map, hz, nsmul_eq_mul] at hs
    simpa [C, trace_add, trace_diagonal] using hs
  · intro s M
    let k := |M| + |s| + 1
    let a := Real.sqrt (k^2+1)
    have hk : 0 < k := by dsimp [k]; positivity
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : a^2 = k^2+1 := Real.sq_sqrt (by positivity)
    have hka : k ≤ a := by
      calc
        k = Real.sqrt (k^2) := (Real.sqrt_sq hk.le).symm
        _ ≤ a := Real.sqrt_le_sqrt (by linarith)
    let d : Fin 2 → ℝ := ![s/2+k, s/2-k]
    have roots (t : ℝ) : (base + diagonal d).charpoly.IsRoot t ↔
        (t-s/2)^2 = a^2 := by
      simp [Polynomial.IsRoot, charpoly_fin_two, trace, Fin.sum_univ_two,
        det_fin_two, base, d, diagonal_apply]
      constructor <;> intro h <;> nlinarith
    refine ⟨d, s/2+a, ?_, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two, d]
      <;> ring
    · dsimp [k] at hka
      linarith [le_abs_self M, neg_abs_le s, abs_nonneg s]
    · apply (roots _).2
      ring
    · intro t ht
      have he := (roots t).1 ht
      by_contra! h
      nlinarith [mul_pos (show 0 < t - s/2 - a by linarith)
        (show 0 < t - s/2 + a by linarith)]
