import OMAStatements.S_mo_332452
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_332452

open Matrix
open scoped BigOperators

/-- Compare a six-cycle with two disjoint triangles on the same six vertices. -/
private def internalEdge (cycle : Bool) (i j : ℕ) : Bool :=
  if cycle then decide ((i + 1) % 6 = j ∨ (j + 1) % 6 = i)
  else decide (i ≠ j ∧ i / 3 = j / 3)

private def graphEdge (cycleFirst : Bool) (i j : ℕ) : Bool :=
  if i < 6 ∧ j < 6 then internalEdge cycleFirst i j
  else if 6 ≤ i ∧ i < 12 ∧ 6 ≤ j ∧ j < 12 then
    internalEdge (!cycleFirst) (i - 6) (j - 6)
  else decide ((i = 12 ∧ j < 6) ∨ (j = 12 ∧ i < 6))

private def graphMatrix (cycleFirst : Bool) : Mat :=
  Matrix.of fun i j => if graphEdge cycleFirst i.val j.val then 1 else 0

private def vertices : Fin 13 → Fin 3 :=
  fun i => if i.val < 6 then 0 else if i.val < 12 then 1 else 2

private def quotient : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then 2 else if j.val = 2 then 1 else 0
    else if i.val = 1 then
      if j.val = 1 then 2 else 0
    else if j.val = 0 then 6 else 0

private theorem graphMatrix_adj (cycleFirst : Bool) : IsAdjacency (graphMatrix cycleFirst) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases cycleFirst <;> fin_cases i <;> decide +kernel
  · cases cycleFirst <;> decide +kernel
  · intro i
    cases cycleFirst <;> fin_cases i <;> decide +kernel

private theorem graphMatrix_equitable : CommonEquitable (graphMatrix true) (graphMatrix false) := by
  refine ⟨vertices, quotient, ?_, ?_⟩
  · intro j
    refine ⟨if j.val = 0 then 0 else if j.val = 1 then 6 else 12, ?_⟩
    revert j
    decide +kernel
  · decide +kernel

/-- The involution fixes the cell constants and switches the two zero-sum subspaces. -/
private def switchMatrix : Mat :=
  Matrix.of fun i j =>
    if i.val < 12 ∧ j.val < 12 then
      if i.val / 6 = j.val / 6 then 1 / 6
      else (if i.val % 6 = j.val % 6 then 1 else 0) - 1 / 6
    else if i = j then 1 else 0

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private theorem switch_sq : switchMatrix * switchMatrix = 1 := by
  apply Matrix.ext
  simp only [Matrix.one_apply]
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private theorem switch_intertwines :
    graphMatrix true * switchMatrix = switchMatrix * graphMatrix false := by
  apply Matrix.ext
  decide +kernel

private theorem graphMatrix_cospectral :
    (graphMatrix true).charpoly = (graphMatrix false).charpoly := by
  calc
    (graphMatrix true).charpoly = (graphMatrix true * (switchMatrix * switchMatrix)).charpoly := by
      rw [switch_sq, mul_one]
    _ = ((graphMatrix true * switchMatrix) * switchMatrix).charpoly := by rw [mul_assoc]
    _ = (switchMatrix * (graphMatrix true * switchMatrix)).charpoly :=
      Matrix.charpoly_mul_comm _ _
    _ = (switchMatrix * (switchMatrix * graphMatrix false)).charpoly := by rw [switch_intertwines]
    _ = (graphMatrix false).charpoly := by rw [← mul_assoc, switch_sq, one_mul]

private def degreeVector : Fin 13 → ℚ :=
  fun i => if i.val < 6 then 3 else if i.val < 12 then 2 else 6

private theorem graphMatrix_degree (cycleFirst : Bool) :
    (fun i => ∑ j, graphMatrix cycleFirst i j) = degreeVector := by
  funext i
  revert i
  cases cycleFirst <;> decide +kernel

private def degreeDiag : Expr := .rowDiag .variable

/-- On the three degree classes this takes values 1, 0, and 0 respectively. -/
private def projector : Expr :=
  .scale (1 / 3)
    (.mul (.add degreeDiag (.scale (-2) .identity))
      (.add (.scale 6 .identity) (.scale (-1) degreeDiag)))

private def flag (i : Fin 13) : ℚ :=
  if i.val < 6 then 1 else 0

private theorem eval_projector (cycleFirst : Bool) :
    eval (graphMatrix cycleFirst) projector = diagonal flag := by
  simp only [projector, degreeDiag, eval, graphMatrix_degree, ← diagonal_one,
    ← diagonal_smul, diagonal_add, diagonal_mul_diagonal]
  congr 1
  funext i
  revert i
  decide +kernel

private def probe : Expr := .mul (.mul projector .variable) projector

private def firstCell (cycleFirst : Bool) : Mat :=
  Matrix.of fun i j => if i.val < 6 ∧ j.val < 6 then graphMatrix cycleFirst i j else 0

private theorem eval_probe (cycleFirst : Bool) :
    eval (graphMatrix cycleFirst) probe = firstCell cycleFirst := by
  simp only [probe, eval, eval_projector]
  apply Matrix.ext
  intro i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
    simp [firstCell, flag, hi, hj]

/-- A nonzero vector in the 1-eigenspace of the six-cycle. -/
private def cycleVector : Fin 13 → ℚ :=
  fun i => if i.val = 0 ∨ i.val = 1 then 1 else if i.val = 3 ∨ i.val = 4 then -1 else 0

private theorem cycle_singular : ((1 : Mat) - firstCell true).det = 0 := by
  apply (Matrix.exists_mulVec_eq_zero_iff (M := (1 : Mat) - firstCell true)).mp
  refine ⟨cycleVector, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    change (1 : ℚ) = 0 at h0
    exact one_ne_zero h0
  · funext i
    revert i
    decide +kernel

/-- The blocks of the inverse on the triangles are (I - J) / 2. -/
private def triangleInverse : Mat :=
  Matrix.of fun i j =>
    if i.val < 6 ∧ j.val < 6 then
      if i.val / 3 = j.val / 3 then (if i = j then 0 else -1 / 2) else 0
    else if i = j then 1 else 0

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private theorem triangles_nonsingular : ((1 : Mat) - firstCell false).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := triangleInverse)
  apply Matrix.ext
  simp only [Matrix.one_apply]
  decide +kernel

private theorem probe_separates :
    (eval (graphMatrix true) probe).charpoly ≠ (eval (graphMatrix false) probe).charpoly := by
  intro h
  have h' := congrArg (Polynomial.eval (1 : ℚ)) h
  simp only [eval_probe, Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_one] at h'
  exact triangles_nonsingular (h'.symm.trans cycle_singular)

end OMA.S_mo_332452

theorem OMA.solution : type_of% @OMA.S_mo_332452.main := by
  open OMA.S_mo_332452 in
  exact ⟨graphMatrix true, graphMatrix false, graphMatrix_adj true, graphMatrix_adj false,
    graphMatrix_equitable, graphMatrix_cospectral, probe, probe_separates⟩
