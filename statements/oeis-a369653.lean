import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Asymptotic mean of the primorial-base arithmetic derivative modulo three
Source: https://oeis.org/A369653 (Antti Karttunen, 2024)
Credit: @NOELOO6

Read n in mixed radix with consecutive prime bases. A digit e in the
position of p contributes p^e to the encoded product. The recursive
pair evaluates this product and its arithmetic derivative, using p′=1,
(p^e)′=e p^(e−1), and the product rule. The characteristic function
tests divisibility of the derivative by three.
-/
namespace OMA.S_oeis_a369653
open Finset Filter
noncomputable section

def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def prepend (p e : ℕ) (v : ℕ×ℕ) : ℕ×ℕ :=
  (p^e*v.1, e*p^(e-1)*v.1 + p^e*v.2)

def jet (i n : ℕ) : ℕ×ℕ :=
  if h : n=0 then (1,0) else
    prepend (primeAt i) (n % primeAt i) (jet (i+1) (n / primeAt i))
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (show (primeAt i).Prime from Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).one_lt

def characteristic (n : ℕ) : ℝ := if 3 ∣ (jet 0 n).2 then 1 else 0

def partialSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j∈range n,f j

def average (f : ℕ → ℝ) (n : ℕ) : ℝ := partialSum f n/n

theorem main : Tendsto (average characteristic) atTop (nhds (4/9)) := by
  sorry

end
end OMA.S_oeis_a369653
