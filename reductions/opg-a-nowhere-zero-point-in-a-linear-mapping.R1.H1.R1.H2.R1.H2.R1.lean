import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1

-- Credit: @menelikbaye-digitalmethod

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1

/-- The finite-dimensional base, including the twelve-dimensional case. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 12 → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det → ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- A six-coordinate direction contracts the problem to smaller dimensions.
Both support counts refer to the same nonzero vector and its image. -/
def H2 : Prop := ∀ n : ℕ, 12 < n → (∀ m < n, ∀ (A : Matrix (Fin m) (Fin m) (ZMod 5)), IsUnit A.det → ∃ x y : Fin m → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) →
  ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det → ∀ v : Fin n → ZMod 5,
    v ≠ 0 → (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card ≤ 6 → ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- Only graph codes of minimum Hamming distance at least seven remain. -/
def H3 : Prop := ∀ n : ℕ, 12 < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
  (∀ v : Fin n → ZMod 5, v ≠ 0 → 7 ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card) → ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → H3 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1.H2 := by
  classical
  intro base sparse dense n _
  suffices all : ∀ n : ℕ, ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det → ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y from all n
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hA
    by_cases small : n ≤ 12
    · exact base n small A hA
    by_cases high : ∀ v : Fin n → ZMod 5, v ≠ 0 → 7 ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card + (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card
    · exact dense n (by omega) A hA high
    push Not at high
    obtain ⟨v,hv,low⟩ := high
    exact sparse n (by omega) (fun m hm => ih m hm) A hA v hv (by omega)

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1
