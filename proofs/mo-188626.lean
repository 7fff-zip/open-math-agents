import OMAStatements.S_mo_188626
import Mathlib

open Matrix OMA.S_mo_188626

private theorem next_walk {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (v : V → R) (n : ℕ) :
    A ^ (n + 1) *ᵥ v = A *ᵥ (A ^ n *ᵥ v) := by
  rw [pow_succ', mulVec_mulVec]

private theorem walk_characterization (V R : Type) [Fintype V] [DecidableEq V] [CommRing R]
    (A B : Matrix V V R) (v : V → R) :
    (∀ k : ℕ, A ^ k *ᵥ v = B ^ k *ᵥ v) ↔
      (∀ w ∈ walkSpan A v, A *ᵥ w = B *ᵥ w) := by
  constructor
  · intro h
    have hspan : walkSpan A v ≤ LinearMap.eqLocus A.mulVecLin B.mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change A *ᵥ (A ^ k *ᵥ v) = B *ᵥ (A ^ k *ᵥ v)
      calc
        A *ᵥ (A ^ k *ᵥ v) = A ^ (k + 1) *ᵥ v := (next_walk A v k).symm
        _ = B ^ (k + 1) *ᵥ v := h (k + 1)
        _ = B *ᵥ (B ^ k *ᵥ v) := next_walk B v k
        _ = B *ᵥ (A ^ k *ᵥ v) := congrArg (fun w => B *ᵥ w) (h k).symm
    intro w hw
    exact hspan hw
  · intro h k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [next_walk, next_walk]
      have hw : A ^ k *ᵥ v ∈ walkSpan A v := Submodule.subset_span ⟨k, rfl⟩
      rw [h _ hw, ih]

private def adj (edges : List (Fin 10 × Fin 10)) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j => if (i, j) ∈ edges ∨ (j, i) ∈ edges then 1 else 0

-- The switches keep the neighbors at vertices 8 and 9 fixed.
private def fixedEdges : List (Fin 10 × Fin 10) :=
  [(1, 8), (1, 9), (5, 8), (5, 9), (2, 8), (3, 9), (6, 8), (7, 9)]

private def edgesA : List (Fin 10 × Fin 10) :=
  [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7)] ++ fixedEdges

private def edgesB : List (Fin 10 × Fin 10) :=
  [(0, 6), (0, 7), (1, 6), (1, 7), (4, 2), (4, 3), (5, 2), (5, 3)] ++ fixedEdges

private abbrev graphA := adj edgesA
private abbrev graphB := adj edgesB

private def ones : Fin 10 → ℤ := fun _ => 1

private def degrees : Fin 10 → ℤ := ![2, 4, 3, 3, 2, 4, 3, 3, 4, 4]

private def linearProfile (c d : ℤ) : Fin 10 → ℤ := c • ones + d • degrees

private theorem row_sums :
    graphA *ᵥ ones = degrees ∧ graphB *ᵥ ones = degrees := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

private theorem weighted_sums :
    graphA *ᵥ degrees = linearProfile (-2) 4 ∧
      graphB *ᵥ degrees = linearProfile (-2) 4 := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

-- Both graph actions agree on the span of the all-ones and degree vectors.
private theorem action (A : Matrix (Fin 10) (Fin 10) ℤ) (h₁ : A *ᵥ ones = degrees)
    (h₂ : A *ᵥ degrees = linearProfile (-2) 4) (c d : ℤ) :
    A *ᵥ linearProfile c d = linearProfile (-2 * d) (c + 4 * d) := by
  have h :
      A *ᵥ (c • ones + d • degrees) = c • degrees + d • linearProfile (-2) 4 := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, h₁, h₂]
  change A *ᵥ (c • ones + d • degrees) = _
  rw [h]
  funext i
  simp only [linearProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones]
  ring

private theorem common_profiles (k : ℕ) :
    ∃ c d : ℤ, graphA ^ k *ᵥ ones = linearProfile c d ∧
      graphB ^ k *ᵥ ones = linearProfile c d := by
  induction k with
  | zero => exact ⟨1, 0, by simp [linearProfile], by simp [linearProfile]⟩
  | succ k ih =>
    obtain ⟨c, d, hA, hB⟩ := ih
    refine ⟨-2 * d, c + 4 * d, ?_, ?_⟩
    · rw [next_walk, hA, action graphA row_sums.1 weighted_sums.1]
    · rw [next_walk, hB, action graphB row_sums.2 weighted_sums.2]

private theorem adj_simple (edges : List (Fin 10 × Fin 10)) (hn : ∀ i, (i, i) ∉ edges) :
    simpleAdjacency (adj edges) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [adj, or_comm]
  · intro i
    simp [adj, hn i]
  · intro i j
    unfold adj
    split <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_188626.main := by
  refine ⟨walk_characterization, graphA, graphB, ?_, ?_, ?_, ?_, ?_⟩
  · exact adj_simple edgesA (by intro i; fin_cases i <;> decide +kernel)
  · exact adj_simple edgesB (by intro i; fin_cases i <;> decide +kernel)
  · intro k
    obtain ⟨c, d, hA, hB⟩ := common_profiles k
    exact hA.trans hB.symm
  · exact ⟨1, 4, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro i j
    have h : ∀ p ∈ (Finset.univ : Finset (Fin 10 × Fin 10)), graphB p.1 p.2 = 1 →
        ¬(degree graphB p.1 = 4 ∧ degree graphB p.2 = 2) := by decide +kernel
    exact h (i, j) (Finset.mem_univ _)
