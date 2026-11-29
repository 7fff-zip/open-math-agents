import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Stable nullity of a uniform binary matrix
Source: https://oeis.org/A385355 (Geoffrey Critzer, June 2025)
Credit: @NOELOO6

The count is taken over all binary square matrices. The product qfactorial
is OEIS A005329. The first two conclusions give the finite formula and
the corrected limit. The last conclusion disproves the product written
in the original comment at k=4.
-/
namespace OMA.S_oeis_a385355
open Finset Filter
open scoped Topology
noncomputable section

/-- The numerator counts the actual matrices with the specified nullity of their nth power. -/
def probability (n k : ℕ) : ℝ := (Nat.card {A : Matrix (Fin n) (Fin n) (ZMod 2) //
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A^n)))=k}:ℝ)/(2:ℝ)^(n*n)

def qfactorial (k : ℕ) := ∏ j∈range k,((2:ℕ)^(j+1)-1)

def ratio (k : ℕ) : ℝ := (2:ℝ)^(k.choose 2)/(qfactorial k:ℝ)

def productLimit (c : ℝ) : ℝ := ∏' j : ℕ, (1-c/(2:ℝ)^(j+1))

theorem main :
    (∀ n k : ℕ, k≤n → probability n k=ratio k*(∏ j∈range n,(1-1/(2:ℝ)^(j+1)))) ∧
    (∀ k : ℕ, Tendsto (fun n => probability n k) atTop (𝓝 (ratio k*productLimit 1))) ∧
    ¬ Tendsto (fun n => probability n 4) atTop (𝓝 (productLimit (ratio 4))) := by
  sorry

end
end OMA.S_oeis_a385355
