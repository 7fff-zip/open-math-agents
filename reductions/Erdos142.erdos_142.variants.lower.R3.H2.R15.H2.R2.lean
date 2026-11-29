import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2

open Filter Finset

/-- Shift averaging. Sum the reciprocal weights on [M+1,N] over all
differences between this interval and A. There are at most 2N differences.
The total weight is the harmonic interval sum times the size of A, so even
after pigeonholing the colour one obtains mass bounded below in terms of C. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ (c : ℕ → Fin ⌈C * Real.log (N : ℝ)⌉₊) (A : Finset ℕ),
      A ⊆ Icc 1 N → N ≤ 2 * A.card →
      ∃ (T : Finset ℕ) (u v : ℕ) (j : Fin ⌈C * Real.log (N : ℝ)⌉₊),
        (∀ x ∈ T, M < x) ∧ ε ≤ ∑ x ∈ T, (x : ℝ)⁻¹ ∧
        ∀ x ∈ T, ∃ y ∈ A, x + u = y + v ∧ c y = j

/-- Glue finite witnesses escaping to infinity. One can thin each witness
to a single class of narrow geometric shells, retaining a fixed fraction
of its mass. Space the witnesses far apart. In a crossing progression
the first two points in the last witness would have ratio close to two
if only one earlier point occurs. Two earlier points cannot reach that witness. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε →
    (∀ M : ℕ, ∃ T : Finset ℕ, (∀ x ∈ T, M < x) ∧
      ε ≤ ∑ x ∈ T, (x : ℝ)⁻¹ ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) →
    ∃ S : Set ℕ, (¬ Summable (fun x : S => (x.val : ℝ)⁻¹)) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- The infinite reciprocal-sum progression theorem, restricted to k ≥ 4. -/
def H3 : Prop :=
  ∀ (S : Set ℕ), (¬ Summable (fun x : S => (x.val : ℝ)⁻¹)) →
    ∀ k : ℕ, 4 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15.H2 := by
  classical
  intro havg hglue hinf k hk C hC
  obtain ⟨ε, hε, hav⟩ := havg C hC
  have hbound : ∃ M : ℕ, ∀ T : Finset ℕ, (∀ x ∈ T, M < x) →
      ε ≤ ∑ x ∈ T, (x : ℝ)⁻¹ →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T := by
    by_contra h
    obtain ⟨S, hdiv, hfree⟩ := hglue k hk ε hε (by
      intro M
      by_contra hn
      apply h
      refine ⟨M, fun T hT hw => ?_⟩
      by_contra hf
      exact hn ⟨T, hT, hw, hf⟩)
    exact hfree (hinf S hdiv k hk)
  obtain ⟨M, hM⟩ := hbound
  filter_upwards [hav M] with N hN c A hA hsize
  obtain ⟨T, u, v, j, hT, hw, htranslate⟩ := hN c A hA hsize
  obtain ⟨a, d, hd, hap⟩ := hM T hT hw
  obtain ⟨b, _, hb, hcol⟩ := htranslate a (by simpa using hap 0 (by omega))
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hy, he, hj⟩ := htranslate _ (hap i hi)
  have e : b + i * d = y := by omega
  exact ⟨e ▸ hy, by rw [e, hj, hcol]⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2
