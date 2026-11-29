import OMAStatements.S_mo_265178
import Mathlib

open OMA.S_mo_265178

private theorem reduceCols {m n : ℕ} (v : Fin n → Fin m → ℝ) (b : Fin m → ℝ)
    (s : Finset (Fin n)) (x : Fin n → ℝ) (hn : ∀ j ∈ s, 0 ≤ x j)
    (he : ∑ j ∈ s, x j • v j = b) :
    ∃ (t : Finset (Fin n)) (w : Fin n → ℝ), LinearIndepOn ℝ v (↑t : Set _) ∧
      (∀ j ∈ t, 0 ≤ w j) ∧ ∑ j ∈ t, w j • v j = b := by
  classical
  by_cases hi : LinearIndepOn ℝ v (↑s : Set _)
  · exact ⟨s, x, hi, hn, he⟩
  obtain ⟨f, hf, k, hk, hfk⟩ := not_linearIndepOn_finset_iff.mp hi
  have dep : ∃ g : Fin n → ℝ, (∑ j ∈ s, g j • v j = 0) ∧ ∃ j ∈ s, 0 < g j := by
    rcases lt_or_gt_of_ne hfk with h | h
    · exact ⟨fun j => -f j, by simpa [neg_smul, ← Finset.sum_neg_distrib] using congrArg Neg.neg hf,
        k, hk, neg_pos.mpr h⟩
    · exact ⟨f, hf, k, hk, h⟩
  obtain ⟨g, hg, j, hj, hgj⟩ := dep
  let p := s.filter fun i => 0 < g i
  obtain ⟨k, hkp, hmin⟩ := p.exists_min_image (fun i => x i / g i)
    ⟨j, Finset.mem_filter.mpr ⟨hj, hgj⟩⟩
  obtain ⟨hks, hgk⟩ := Finset.mem_filter.mp hkp
  let c := x k / g k
  have hc : 0 ≤ c := div_nonneg (hn k hks) hgk.le
  let y := fun i => x i - c * g i
  have hyk : y k = 0 := by simp [y, c, ne_of_gt hgk]
  have hy : ∀ i ∈ s.erase k, 0 ≤ y i := by
    intro i hi
    have his := Finset.mem_of_mem_erase hi
    by_cases hp : 0 < g i
    · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (hmin i (Finset.mem_filter.mpr ⟨his, hp⟩)))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hp)).trans (hn i his))
  have he' : ∑ i ∈ s.erase k, y i • v i = b := calc
    _ = ∑ i ∈ s, y i • v i := by
      simpa [hyk] using Finset.sum_erase_add (s := s) (fun i => y i • v i) hks
    _ = b := by simp only [y, sub_smul, Finset.sum_sub_distrib, mul_smul,
                            ← Finset.smul_sum, hg, smul_zero, sub_zero, he]
  exact reduceCols v b (s.erase k) y hy he'
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hks

theorem OMA.solution : type_of% @OMA.S_mo_265178.main := by
  classical
  intro m n A b _ ⟨x, hx, he⟩
  let v : Fin n → Fin m → ℝ := fun j i => A i j
  have he' : ∑ j, x j • v j = b := by
    rw [← he]
    ext i
    simp [Matrix.mulVec, dotProduct, v, Finset.sum_apply, mul_comm]
  obtain ⟨s, w, hi, hw, hs⟩ := reduceCols v b Finset.univ x (fun i _ => hx i) he'
  let hsub : (↑s : Set (Fin n)) ⊆ Set.univ := Set.subset_univ _
  let B := hi.extend hsub
  let y : Fin n → ℝ := fun j => if j ∈ s then w j else 0
  refine ⟨B, y, hi.linearIndepOn_extend hsub, ?_, ?_, ?_, ?_⟩
  · simpa [Set.image_univ] using hi.span_image_extend_eq_span_image hsub
  · intro j
    by_cases hj : j ∈ s
    · simpa [y, hj] using hw j hj
    · simp [y, hj]
  · intro j hj
    have hj' : j ∉ s := fun h => hj (hi.subset_extend hsub h)
    simp [y, hj']
  · rw [← hs]
    ext i
    simp [Matrix.mulVec, dotProduct, v, y, Finset.sum_apply, mul_ite, mul_comm]
