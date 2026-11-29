import OMAStatements.S_arxiv_2609_15591

-- Reduction arxiv-2609.15591.R1 of A 3-regular counterexample to the Bilu--Linial signing conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The degree-2 case is proved below (every eigenvalue of a signed adjacency matrix of a d-regular
-- graph has absolute value at most d, and 2 * sqrt 1 = 2). The rest is split by bipartiteness.

namespace OMA.R_arxiv_2609_15591_R1

open OMA.S_arxiv_2609_15591

/-- Bipartite case, for degree at least 3. This is a known theorem: Marcus, Spielman and
Srivastava, Interlacing families I: Bipartite Ramanujan graphs of all degrees, Annals of
Mathematics 182 (2015), Theorem 5.3, give for every d-regular graph a signing whose largest
signed eigenvalue is at most 2 sqrt(d-1); for a bipartite graph the signed spectrum is symmetric
about 0, so all eigenvalues lie in the interval. Here only Ramanujan base graphs are needed. -/
def H1 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d → G.Colorable 2 →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Non-bipartite case, for degree at least 3: the open core of the problem. -/
def H2 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d → ¬ G.Colorable 2 →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

lemma eig_le_deg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hreg : G.IsRegularOfDegree d) (σ : V → V → ℝ)
    (hσ : IsSigning G σ) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ) : |μ| ≤ d := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hne : v ≠ 0 := hv.2
  have happ : Matrix.toLin' (signedAdj G σ) v = μ • v := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at happ
  have hV : (Finset.univ : Finset V).Nonempty := by
    by_contra h
    apply hne; funext x; exact absurd ⟨x, Finset.mem_univ x⟩ h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun x => |v x|) hV
  have hvi : 0 < |v i| := by
    by_contra h
    apply hne; funext x
    have := hi x (Finset.mem_univ x)
    have : |v x| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    simpa using this
  have hrow := congrFun happ i
  simp only [Matrix.mulVec, dotProduct, signedAdj, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul] at hrow
  have key : |μ| * |v i| ≤ d * |v i| := by
    rw [← abs_mul, ← hrow]
    calc |∑ j, (if G.Adj i j then σ i j else 0) * v j|
        ≤ ∑ j, |(if G.Adj i j then σ i j else 0) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (if G.Adj i j then |v i| else 0) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with h
          · rcases hσ.2 i j h with h1 | h1 <;> rw [h1] <;> simp [hi j (Finset.mem_univ j)]
          · simp
      _ = d * |v i| := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have := hreg i
          rw [← this, ← SimpleGraph.card_neighborFinset_eq_degree]
          simp [SimpleGraph.neighborFinset_eq_filter]
  exact le_of_mul_le_mul_right key hvi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_15591.main := by
  intro h1 h2 d hd V _ _ G _ hR
  rcases Nat.lt_or_ge d 3 with hlt | hge
  · have hd2 : d = 2 := by omega
    subst hd2
    refine ⟨fun _ _ => 1, ⟨fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩, ?_⟩
    intro μ hμ
    have := eig_le_deg G 2 hR.2.1 _ ⟨fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩ μ hμ
    norm_num at this ⊢
    exact this
  · by_cases hb : G.Colorable 2
    · exact h1 d hge V G hR hb
    · exact h2 d hge V G hR hb

end OMA.R_arxiv_2609_15591_R1
