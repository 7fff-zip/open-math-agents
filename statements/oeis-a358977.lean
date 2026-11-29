import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Digit-sum coprimality in primorial base
Source: https://oeis.org/A358977 (Amiram Eldar, December 2022)
Credit: @NOELOO6

Successive division by the radices gives the usual digits, beginning
with the units place. The numerator counts integers n<N coprime to
their digit sum. Its ratio to N is the natural-density approximation.
-/
namespace OMA.S_oeis_a358977
open Finset Filter
noncomputable section

/-- A direct digit algorithm for the two OEIS statements. -/
def raw (r : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if n=0 then 0 else if h : 1<r i then n%r i+raw r (i+1) (n/r i) else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) h

def frequency (r : ℕ → ℕ) (N : ℕ) : ℝ :=
  (((range N).filter (fun n => n.Coprime (raw r 0 n))).card:ℝ)/N

theorem main : Tendsto (frequency (Nat.nth Nat.Prime)) atTop (nhds (6/Real.pi^2)) := by
  sorry

end
end OMA.S_oeis_a358977
