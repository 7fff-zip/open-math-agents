import OMAStatements.S_mo_336029
import Mathlib

private theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let A : Matrix (Fin n) (Fin n) (ZMod 2) :=
        fun i j => if G.Adj i j then 1 else 0
      let matchings := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        σ⁻¹ = σ ∧ ∀ i, G.Adj (σ i) i)
      A.det = (matchings.card : ZMod 2) := by
  intro n G d A matchings
  classical
  let fixed : Equiv.Perm (Fin n) → Prop := fun σ => σ⁻¹ = σ
  let linked : Equiv.Perm (Fin n) → Prop := fun σ => ∀ i, G.Adj (σ i) i
  let weight : Equiv.Perm (Fin n) → ZMod 2 := fun σ => ∏ i, A (σ i) i
  have hweight (σ : Equiv.Perm (Fin n)) : weight σ = if linked σ then 1 else 0 := by
    by_cases h : linked σ
    · rw [if_pos h]
      change (∏ i, A (σ i) i) = 1
      exact Finset.prod_eq_one (fun i _ => if_pos (h i))
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, ¬G.Adj (σ i) i := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hinv (σ : Equiv.Perm (Fin n)) : weight σ⁻¹ = weight σ := by
    symm
    unfold weight
    apply Fintype.prod_equiv σ
    intro i
    simp [A, G.adj_comm]
  have twice (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hsign (σ : Equiv.Perm (Fin n)) :
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · rw [h]
      decide
  let nonfixed := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ fixed σ)
  have hcancel : (∑ σ ∈ nonfixed, weight σ) = 0 := by
    refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      rw [hinv]
      exact twice _
    · intro σ hσ _
      exact (Finset.mem_filter.mp hσ).2
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ⁻¹, ?_⟩
      intro he
      exact (Finset.mem_filter.mp hσ).2 (by simpa [fixed] using he.symm)
    · intro σ _
      exact inv_inv σ
  rw [Matrix.det_apply']
  change (∑ σ, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ZMod 2) * weight σ) = _
  simp only [hsign, one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fixed]
  change (∑ σ ∈ Finset.univ.filter fixed, weight σ) + (∑ σ ∈ nonfixed, weight σ) = _
  rw [hcancel, add_zero]
  simp_rw [hweight]
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp [matchings, fixed, linked, and_comm]

theorem OMA.solution : type_of% @OMA.S_mo_336029.main := main
