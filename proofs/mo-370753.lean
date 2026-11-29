import OMAStatements.S_mo_370753
import Mathlib

namespace OMA.P_mo_370753

private theorem fill : ∀ (m : ℕ) (capacity : Fin m → ℕ) (total : ℕ),
    total ≤ ∑ i, capacity i →
    ∃ count : Fin m → ℕ, (∑ i, count i) = total ∧ ∀ i, count i ≤ capacity i := by
  intro m
  induction m with
  | zero =>
    intro capacity total h
    simp at h
    subst total
    exact ⟨capacity, by simp, fun _ ↦ le_rfl⟩
  | succ m ih =>
    intro capacity total h
    let first := min total (capacity 0)
    have hrest : total - first ≤ ∑ i : Fin m, capacity i.succ := by
      rw [Fin.sum_univ_succ] at h
      dsimp [first]
      omega
    obtain ⟨rest, hsum, hcap⟩ := ih (fun i ↦ capacity i.succ) (total - first) hrest
    refine ⟨Fin.cons first rest, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      exact Nat.add_sub_of_le (min_le_left _ _)
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [first]
      · simpa using hcap j

private theorem main : ∀ (m ants deadline : ℕ) (length : Fin m → ℕ), (∀ i, 0 < length i) →
    ((∃ count : Fin m → ℕ, (∑ i, count i) = ants ∧
      ∀ i, 0 < count i → length i + count i - 1 ≤ deadline) ↔
    ants ≤ ∑ i, (deadline + 1 - length i)) := by
  intro m ants deadline length _
  constructor
  · rintro ⟨count, hsum, hbound⟩
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 0 < count i
    · have := hbound i hi
      omega
    · omega
  · intro h
    obtain ⟨count, hsum, hcap⟩ := fill m (fun i ↦ deadline + 1 - length i) ants h
    refine ⟨count, hsum, fun i hi ↦ ?_⟩
    have := hcap i
    omega

end OMA.P_mo_370753

theorem OMA.solution : type_of% @OMA.S_mo_370753.main := OMA.P_mo_370753.main
