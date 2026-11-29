import OMAReductions.R_Erdos155_erdos_155_R1

/-!
# F(N + 1) ≤ F(N) + 1

Take a Sidon set B ⊆ {1, …, N + 1} of maximal size. Then B \ {N + 1} is a Sidon subset of
{1, …, N} (subsets of Sidon sets are Sidon) of size at least |B| - 1.
-/

open Filter Erdos155 in
theorem OMA.solution : OMA.R_Erdos155_erdos_155_R1.H1 := by
  intro k hk1 hk2
  obtain rfl : k = 1 := by omega
  refine Filter.Eventually.of_forall fun N => ?_
  show Finset.maxSidonSubsetCard (Finset.Icc 1 (N + 1)) ≤
    Finset.maxSidonSubsetCard (Finset.Icc 1 N) + 1
  unfold Finset.maxSidonSubsetCard
  obtain ⟨B, hB, hcard⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 (N + 1)).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ))
    ⟨∅, by simp [IsSidon]⟩ Finset.card
  rw [hcard]
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  have hsub : B.erase (N + 1) ∈
      ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    have hBs : IsSidon (B : Set ℕ) := hB.2
    have hs : ((B.erase (N + 1) : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) :=
      Finset.coe_subset.2 (Finset.erase_subset _ _)
    refine ⟨?_, fun i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ e =>
      hBs i₁ (hs h₁) j₁ (hs h₂) i₂ (hs h₃) j₂ (hs h₄) e⟩
    intro x hx
    obtain ⟨hne, hxB⟩ := Finset.mem_erase.1 hx
    have := hB.1 hxB
    rw [Finset.mem_Icc] at this ⊢
    omega
  have h1 := Finset.le_sup (f := Finset.card) hsub
  have h2 := Finset.pred_card_le_card_erase (s := B) (a := N + 1)
  omega
