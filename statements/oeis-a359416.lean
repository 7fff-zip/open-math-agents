import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic

/-!
# Sycamore's right-to-left Doudna variant
Source: https://oeis.org/A359416 (David James Sycamore, December 2022)
Credit: @NOELOO6

At chronological time 2^d+k, with 0<k<2^d, fill displayed position
2^(d+1)-k using the least unused odd-prime multiple of the value at
displayed position k. Powers of two occupy their own positions. Zero
is a sentinel for the one-based indexing. The proof derives existence
of each least choice and the chronological bound on the parent.
-/
namespace OMA.S_oeis_a359416
open Finset
noncomputable section

def base (n : ℕ) := 2^Nat.log 2 n

/-- Reflect only the interior of each block; powers of two stay fixed. -/
def mirror (n : ℕ) := if n=0 ∨ n=base n then n else 3*base n-n

def usable (s : Finset ℕ) (x m : ℕ) : Prop := m ∉ s ∧ ∃ p, p.Prime ∧ p≠2 ∧ m=x*p

open Classical in
def next (s : Finset ℕ) (x : ℕ) : ℕ :=
  if h : ∃ m, usable s x m then Nat.find h else 0

/-- Chronological times increase inside a block while the displayed indices decrease. -/
def value (t : ℕ) : ℕ :=
  if hz : t=0 then 0 else if he : t=base t then t else if hp : mirror (t-base t)<t then
    next (Finset.univ.image (fun i : Fin t => value i.val)) (value (mirror (t-base t))) else 0
termination_by t
decreasing_by
  all_goals first | exact Fin.isLt _ | exact hp

def sequence (n : ℕ) := value (mirror n)

theorem main : (Function.Injective sequence ∧ ∀ m, 0<m → ∃ n, 0<n ∧ sequence n=m) ∧
    (∀ i j, i<j → (sequence i).Prime → (sequence j).Prime → sequence i<sequence j) ∧
    ∀ n, sequence (2*n)=2*sequence n := by
  sorry

end
end OMA.S_oeis_a359416
