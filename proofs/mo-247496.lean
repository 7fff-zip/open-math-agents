import OMAStatements.S_mo_247496

-- Counterexample from a comment by WhatsUp on the question: Γ = {γ_i}, where γ_i has its only 1
-- in position i. Then y_i ∈ I_{γ_i}, but y_i lies in no I_{γ_j} with j ≠ i.

namespace OMA.P247496

open OMA.S_mo_247496

/-- The sequence with a single `1`, in position `i`. -/
def γ (i : ℕ) : ℕ → Bool := fun j => decide (j = i)

theorem γ_injective : Function.Injective γ := by
  intro i j h
  have := congrFun h i
  simp [γ] at this
  exact this

/-- Evaluation sending `y_i` to `1` and every other variable to `0`. -/
noncomputable def ev (i : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* ℚ :=
  MvPolynomial.eval (fun v => if v = Sum.inr i then 1 else 0)

theorem I_le_ker {i j : ℕ} (hij : j ≠ i) : I ℚ (γ j) ≤ RingHom.ker (ev i) := by
  rw [I, Ideal.span_le]
  rintro _ ⟨m, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, ev, MvPolynomial.eval_X, γ]
  by_cases hm : m = j
  · subst hm
    simp [hij]
  · simp [hm]

theorem yi_mem (i : ℕ) : (MvPolynomial.X (Sum.inr i) : MvPolynomial (ℕ ⊕ ℕ) ℚ) ∈ I ℚ (γ i) := by
  apply Ideal.subset_span
  exact ⟨i, by simp [γ]⟩

theorem disproof_aux : ¬ (∀ (k : Type) [Field k] (Γ : Set (ℕ → Bool)), Γ.Infinite →
    ∃ α ∈ Γ, (I k α : Set (MvPolynomial (ℕ ⊕ ℕ) k)) ⊆
      ⋃ β ∈ Γ, ⋃ (_ : β ≠ α), (I k β : Set (MvPolynomial (ℕ ⊕ ℕ) k))) := by
  intro h
  obtain ⟨α, ⟨i, rfl⟩, hsub⟩ := h ℚ (Set.range γ) (Set.infinite_range_of_injective γ_injective)
  have hy := hsub (yi_mem i)
  simp only [Set.mem_iUnion] at hy
  obtain ⟨β, ⟨j, rfl⟩, hne, hmem⟩ := hy
  have hij : j ≠ i := fun h => hne (by rw [h])
  have := I_le_ker hij hmem
  simp [RingHom.mem_ker, ev] at this

end OMA.P247496

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247496.main) := OMA.P247496.disproof_aux
