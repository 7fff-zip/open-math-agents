import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Kotěšovec's asymptotic formula for Meštrović's Kurepa determinant
Source: https://oeis.org/A236401 (Václav Kotěšovec, November 2017)
Matrix definition: https://arxiv.org/abs/1312.7037
Credit: @NOELOO6

The square matrix has order n−4. In zero-based indices its top row ends
in 3, the bottom row ends in 1,−4 and interior rows end in 2. The limit
is taken along the whole sequence and retains its alternating sign.
-/
namespace OMA.S_oeis_a236401
open Filter
noncomputable section

def entry (m i j : ℕ) : ℤ :=
  if i=0 then (if j+1=m then 3 else 1)
  else if i+1=m then (if j+1=m then -4 else if j+2=m then 1 else 0)
  else if j+1=m then 2 else if j+2 < i then 0
  else if i=j+1 then (i:ℤ)+2 else 1

def original (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j => entry m i j

def kurepa (n : ℕ) : ℤ := (original (n-4)).det

def equivalent (n : ℕ) : ℝ :=
  -((-1:ℝ)^n) * (n.factorial:ℝ) * Real.exp (-1) / (n:ℝ)^4

theorem main : Tendsto (fun n => (kurepa n:ℝ)/equivalent n) atTop (nhds 1) := by
  sorry

end
end OMA.S_oeis_a236401
