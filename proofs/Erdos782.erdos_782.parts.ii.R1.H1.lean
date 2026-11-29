import OMAReductions.R_Erdos782_erdos_782_parts_ii_R1

/-!
# Hilbert cubes of squares in dimensions 0 to 3

Explicit cubes: dimension 0 is {0}; dimension 1 is 0 + {0, 1}; dimension 2 is
0 + {0, 9} + {0, 16} (the squares 0, 9, 16, 25); dimension 3 is 1 + {0, 528} + {0, 840} + {0, 840},
whose eight elements are 1, 529, 841, 841, 1369, 1369, 1681, 2209, that is 1², 23², 29², 29²,
37², 37², 41², 47². The generators need not be distinct in the statement.
-/

namespace OMA.Erdos782H1

open Erdos782

lemma cube_sq {d : ℕ} (a : ℤ) (b : Fin d → ℤ)
    (h : ∀ ε : Finset (Fin d), IsSquare (a + ∑ i ∈ ε, b i)) :
    hilbertCube a b ⊆ {n : ℤ | IsSquare n} := by
  rintro x ⟨ε, rfl⟩
  exact h ε

lemma sum_fin2 (b : Fin 2 → ℤ) (ε : Finset (Fin 2)) :
    ∑ i ∈ ε, b i = (if (0 : Fin 2) ∈ ε then b 0 else 0) + (if (1 : Fin 2) ∈ ε then b 1 else 0) := by
  have h := Fin.sum_univ_two (fun i => if i ∈ ε then b i else 0)
  rw [← h, Finset.sum_ite_mem, Finset.univ_inter]

lemma sum_fin3 (b : Fin 3 → ℤ) (ε : Finset (Fin 3)) :
    ∑ i ∈ ε, b i = (if (0 : Fin 3) ∈ ε then b 0 else 0) + (if (1 : Fin 3) ∈ ε then b 1 else 0) +
      (if (2 : Fin 3) ∈ ε then b 2 else 0) := by
  have h := Fin.sum_univ_three (fun i => if i ∈ ε then b i else 0)
  rw [← h, Finset.sum_ite_mem, Finset.univ_inter]

end OMA.Erdos782H1

open Erdos782 OMA.Erdos782H1 in
theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R1.H1 := by
  intro d hd
  interval_cases d
  · exact ⟨0, ![], fun i => i.elim0, cube_sq _ _ (by decide)⟩
  · refine ⟨0, ![1], by decide, cube_sq _ _ ?_⟩
    decide
  · refine ⟨0, ![9, 16], by decide, cube_sq _ _ ?_⟩
    intro ε
    rw [sum_fin2]
    by_cases h0 : (0 : Fin 2) ∈ ε <;> by_cases h1 : (1 : Fin 2) ∈ ε <;>
      simp only [h0, h1, if_true, if_false] <;>
      first
        | exact ⟨0, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩
  · refine ⟨1, ![528, 840, 840], by decide, cube_sq _ _ ?_⟩
    intro ε
    rw [sum_fin3]
    by_cases h0 : (0 : Fin 3) ∈ ε <;> by_cases h1 : (1 : Fin 3) ∈ ε <;>
      by_cases h2 : (2 : Fin 3) ∈ ε <;>
      simp only [h0, h1, h2, if_true, if_false] <;>
      first
        | exact ⟨1, by decide⟩ | exact ⟨23, by decide⟩ | exact ⟨29, by decide⟩
        | exact ⟨37, by decide⟩ | exact ⟨41, by decide⟩ | exact ⟨47, by decide⟩

