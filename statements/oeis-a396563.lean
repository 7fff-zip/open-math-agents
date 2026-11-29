import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Kurkov's multiple-sum formula for first-kind Stirling determinants
Source: https://oeis.org/A396563 (Mikhail Kurkov, May 2026)
Credit: @NOELOO6

The source matrix has one-based row and column indices. With Lean indices
i,j from 0 through k−1 its entry is the unsigned first-kind Stirling number
at (n+m+i+1,n+j+1). A chain is exactly an m-tuple n ≥ j₁ ≥ ... ≥ jₘ ≥ 0.
The squared product runs over all pairs of positions in increasing order.
The rising node values, falling factorials, and the exterior factorial
normalization below are the factors of the stated conjecture. Empty
products and 0×0 determinants are one.
-/
namespace OMA.S_oeis_a396563
open Finset Matrix Classical
noncomputable section

abbrev Chain (n m : ℕ) := {a : Fin m → Fin (n+1) // Antitone a}

def square {R : Type*} (k : ℕ) (u : ℕ → ℕ → R) : Matrix (Fin k) (Fin k) R := of fun i j => u i j

def original (n k m : ℕ) : ℚ :=
  (square k (fun i j => ((n+m+i+1).stirlingFirst (n+j+1):ℚ))).det

def height {n m : ℕ} (a : Chain n m) (i : Fin m) : ℕ := (a.val i).val
def node {n m : ℕ} (a : Chain n m) (i : Fin m) : ℕ := n+i.val+1-height a i
def spread {n m : ℕ} (a : Chain n m) : ℚ :=
  ∏ i : Fin m,∏ j∈Ioi i, ((height a i:ℚ)-height a j+j.val-i.val)^2
def piece {n m : ℕ} (k : ℕ) (a : Chain n m) (i : Fin m) : ℚ :=
  ((n+i.val).descFactorial (height a i):ℚ)*(node a i:ℚ)^(n+k)/
    ((height a i+m-(i.val+1)).factorial:ℚ)
def summand {n m : ℕ} (k : ℕ) (a : Chain n m) : ℚ :=
  (-1:ℚ)^(∑ i : Fin m,height a i)*spread a*(∏ i : Fin m,piece k a i)
def prediction (n k m : ℕ) : ℚ :=
  (∑ a : Chain n m,summand k a)/(∏ i : Fin m,((n+i.val).factorial:ℚ))

theorem main : ∀ n k m : ℕ, original n k m=prediction n k m := by
  sorry

end
end OMA.S_oeis_a396563
