import OMAStatements.S_mo_245231

open OMA.S_mo_245231

private lemma dissipative_from_intertwiner {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (D : H →L[ℝ] K) (A : H →ₗ.[ℝ] H) (B : K →ₗ.[ℝ] K)
    (hB : Dissipative B) (hD : Intertwines D A B) (x : A.domain) :
    inner ℝ ((D.adjoint.comp D) (A x)) (x : H) ≤ 0 := by
  obtain ⟨y, hy, hBy⟩ := hD x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, ← hBy, ← hy]
  exact hB y

theorem OMA.solution : type_of% @OMA.S_mo_245231.main := by
  intro H K _ _ _ _ _ _ D A hA h x
  rcases h with ⟨S, hG, hS⟩ | ⟨B, hB, hD⟩
  · rw [← hG]
    exact dissipative_from_intertwiner S A A hA hS x
  · exact dissipative_from_intertwiner D A B hB hD x
