import Mathlib

namespace OMA.S_mo_150906

/-- The vertex together with all its graph neighbors. -/
noncomputable def closedNeighborhood {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j => j = i ∨ G.Adj i j)

/-- The largest label in the closed neighborhood of `i`, with labels represented by `1, …, N`. -/
noncomputable def localMaximum {N : ℕ} (G : SimpleGraph (Fin N))
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (closedNeighborhood G i).sup (fun j => (σ j).val + 1)

/-- The set of distinct local-maximum values arising from a labeling. -/
noncomputable def localMaximaValues {N : ℕ} (G : SimpleGraph (Fin N))
    (σ : Equiv.Perm (Fin N)) : Finset ℕ := by
  classical
  exact Finset.univ.image (fun i : Fin N => localMaximum G σ i)

/-- The number of distinct local-maximum values. -/
noncomputable def localMaximaCard {N : ℕ} (G : SimpleGraph (Fin N))
    (σ : Equiv.Perm (Fin N)) : ℕ :=
  (localMaximaValues G σ).card

/-- The expectation under the uniform distribution on all bijective labelings. -/
noncomputable def expectedLocalMaxima {N : ℕ} (G : SimpleGraph (Fin N)) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N), (localMaximaCard G σ : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.Connected → expectedLocalMaxima G ≤ c * (N : ℝ) := by
  sorry

end OMA.S_mo_150906
