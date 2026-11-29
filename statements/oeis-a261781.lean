import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Minimum recurrence order and growth of marked compositions
Source: https://oeis.org/A261781 (Václav Kotěšovec, October 2017)
Credit: @NOELOO6

The original first-part recursion counts compositions with a weakly
increasing word of length d on each part d. Inclusion-exclusion enforces
use of all k letters. A polynomial annihilates a sequence when its
coefficients supply an eventual homogeneous recurrence. The minimum
order is attained over the integers and remains minimal over the complex
numbers. Both asymptotic constants are explicit.
-/
namespace OMA.S_oeis_a261781
open Finset Polynomial Filter
noncomputable section

def marks (j d : ℕ) : ℕ :=
  if j=0 then (if d=0 then 1 else 0) else (j-1+d).choose (j-1)

def unrestricted (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1),marks j (i.val+1)*unrestricted j (n-i.val)
termination_by n => n

def column (k n : ℕ) : ℤ :=
  ∑ j∈range (k+1),(-1:ℤ)^(k-j)*(k.choose j:ℤ)*unrestricted j n

variable {F : Type*} [Field F]

def annihilates (a : ℕ → ℤ) (p : Polynomial F) : Prop :=
  ∃ N,∀ n ≥ N, ∑ r∈range (p.natDegree+1),p.coeff r*(a (n+r):F)=0

def radius (j : ℕ) : ℝ := (1/2:ℝ)^(1/(j:ℝ))
def growth (j : ℕ) : ℝ := (1-radius j)⁻¹
def leading (k : ℕ) : ℝ := radius k*growth k/(2*k)

theorem main : ∀ k : ℕ, 0 < k →
    ((∃ p : ℤ[X],p.Monic ∧ p.natDegree=k*(k+1)/2 ∧
      annihilates (column k) (p.map (Int.castRingHom ℂ))) ∧
     ∀ p : ℂ[X],p≠0 → annihilates (column k) p → k*(k+1)/2 ≤ p.natDegree) ∧
    Tendsto (fun n => (column k n:ℝ)/(leading k*growth k^n)) atTop (nhds 1) := by
  sorry

end
end OMA.S_oeis_a261781
