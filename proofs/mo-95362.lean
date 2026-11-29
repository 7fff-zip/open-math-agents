import OMAStatements.S_mo_95362

-- Disproof for MathOverflow 95362 (the accepted answer's example): a straight cubic piece from (0,0)
-- to (3,0) joined to a curved one ending at (6,3). A polynomial curve containing the segment has a
-- y-coordinate polynomial with infinitely many roots, hence identically 0, so it misses (6,3).

namespace OMA.P95362
open OMA.S_mo_95362 Polynomial

/-- The two pieces of the MO answer: a straight cubic from `(0,0)` to `(3,0)` followed by a
curved one from `(3,0)` to `(6,3)`. -/
noncomputable def P : Fin (3 * 2 + 1) → ℝ × ℝ :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (6, 3)]

theorem y_poly (m : ℕ) (Q : Fin (m + 1) → ℝ × ℝ) (t : ℝ) :
    (bezier m Q t).2 = (∑ k : Fin (m + 1), C ((m.choose k : ℝ) * (Q k).2) * X ^ (k : ℕ) *
      (1 - X) ^ (m - k)).eval t := by
  simp [bezier, eval_finsetSum, Prod.snd_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

end OMA.P95362

open OMA.S_mo_95362 OMA.P95362 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95362.main) := by
  intro H
  obtain ⟨Q, hQ⟩ := H 2 (by norm_num) P
  -- the first piece traces the segment `[0,3] × {0}`
  have seg : ∀ s ∈ Set.Icc (0 : ℝ) 3, ((s, 0) : ℝ × ℝ) ∈ bezier (3 * 2) Q '' Set.Icc 0 1 := by
    intro s hs
    rw [hQ]
    refine Set.mem_iUnion.2 ⟨0, s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    simp [bezier, Fin.sum_univ_four, P, Nat.choose]
    ring
  have top : ((6, 3) : ℝ × ℝ) ∈ bezier (3 * 2) Q '' Set.Icc 0 1 := by
    rw [hQ]
    refine Set.mem_iUnion.2 ⟨1, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [bezier, Fin.sum_univ_four, P, Nat.choose]
  set p := ∑ k : Fin (3 * 2 + 1), C (((3 * 2).choose k : ℝ) * (Q k).2) * X ^ (k : ℕ) *
      (1 - X) ^ (3 * 2 - (k : ℕ)) with hp
  -- infinitely many roots of the `y`-polynomial
  have hinf : {t : ℝ | p.IsRoot t}.Infinite := by
    intro hfin
    have himg : Set.Icc (0 : ℝ) 3 ⊆ (fun t => (bezier (3 * 2) Q t).1) '' {t : ℝ | p.IsRoot t} := by
      intro s hs
      obtain ⟨t, _, ht⟩ := seg s hs
      refine ⟨t, ?_, by simp [ht]⟩
      show p.eval t = 0
      rw [hp, ← y_poly, ht]
    exact Set.Icc_infinite (by norm_num : (0 : ℝ) < 3) ((hfin.image _).subset himg)
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  obtain ⟨t, _, ht⟩ := top
  have := y_poly (3 * 2) Q t
  rw [ht, ← hp, hp0] at this
  simp at this
