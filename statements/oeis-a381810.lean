import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
# The binary partition matrix and its odd and even columns
Source: https://oeis.org/A381810 (Mikhail Kurkov, May 2025)
Credit: @NOELOO6

The triangular matrix is A078121; repeated multiplication and signed binary
sweeps are the source algorithm. Binary partitions are counted by splitting
according to the multiplicity of the largest power of two. The row generating
functions are identified after multiplying by their common denominator.
The finite product box chooses one allowed multiple of each power of two,
and sect extracts exactly the requested residue class. The diagonal claims
use that an integer has 2-adic valuation one precisely when it is 2 modulo 4.
-/
namespace OMA.S_oeis_a381810
open Finset PowerSeries
open scoped Polynomial PowerSeries
noncomputable section

def matrix : (i j : ℕ) → ℕ
  | 0,j => if j=0 then 1 else 0
  | _+1,0 => 1
  | i+1,j+1 => ∑ r : Fin (i+1),matrix i r.val*matrix r.val j
termination_by i j => i
decreasing_by all_goals omega

def applyRow (j : ℕ) (v : ℕ → ℚ) : ℚ := ∑ r∈range (j+1),(matrix j r:ℚ)*v r

def powers : ℕ → ℕ → ℚ
  | 0,_ => 1
  | t+1,j => applyRow j (powers t)

def signed (bit : Bool) (j r : ℕ) : ℚ := if bit then 1 else (-1:ℚ)^(j+r)

def sweep (bit : Bool) (v : ℕ → ℚ) (j : ℕ) :=
  ∑ r∈range (j+1),signed bit j r*(matrix j r:ℚ)*v (r+1)

def digits (n : ℕ) (v : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => v
  | b+1 => sweep (n.testBit (n.log2-b)) (digits n v b)

def array (n k : ℕ) : ℚ :=
  let a := n.factorization 2
  digits n (powers (2*k+1)) (n.log2-a) (a+1)

def ways : ℕ → ℕ → ℚ
  | 0,_ => 1
  | j+1,x => ∑ d∈range (x/2^(j+1)+1),ways j (x-2^(j+1)*d)

def binary (u : ℕ) := ways (u.log2+1) (2*u)

def evenArray (n k : ℕ) := digits n (powers (2*k)) (n.log2-n.factorization 2) (n.factorization 2+1)

def signBlock : ℕ → ℕ → ℚ
  | 0,_ => 1
  | h+1,j => if j<2^h then signBlock h j else -signBlock h (j-2^h)

def thue (j : ℕ) := signBlock (j.log2+1) j

def congr4 (x : ℚ) (r : ℤ) := ∃ z : ℤ, x=4*(z:ℚ)+(r:ℚ)

def diagonal (N : ℕ) := ∑ i∈range N,array (i+1) (N-1-i)

def morseBit (n : ℕ) : ℕ := if n=0 then 0 else (morseBit (n/2)+n%2)%2
termination_by n

def geomP (c m : ℕ) : ℚ[X] := ∑ d∈range m,Polynomial.X^(c*d)

def box (D j : ℕ) : ℚ[X] :=
  ∏ i∈range (j+1),geomP (2^i) (2^(D+1-i))

def sect (w v : ℕ) (f : ℚ⟦X⟧) : ℚ⟦X⟧ := mk fun k => coeff (w*k+v) f

theorem main :
    (∀ n : ℕ, 0<n → ∃ p : ℚ[X], p.natDegree=n.log2+1 ∧ ∀ k : ℕ,p.eval (k:ℚ)=array n k) ∧
    (∀ n : ℕ, 0<n → array n 0=binary n) ∧
    (∀ n k : ℕ, 0<n → array n k=
      ∑ j∈range (k+1),thue j*binary (2^(n.log2+1)*(k-j)+n)) ∧
    (∀ n k : ℕ, 0<n → evenArray n k=
      ∑ j∈range (k+1),thue j*binary (2^(n.log2+1)*(k-j)+(n-2^n.log2))) ∧
    (Nat.Coprime 11 105 ∧ array 1024 10=520779056150578674558382 ∧
      ¬∃ z : ℤ, array 1024 10=22*(z:ℚ)) ∧
    (∀ n : ℕ, 0<n →
      mk (array n)*(1-X)^(n.log2+2)=sect (2^(n.log2+2)) (2*n) (box (n.log2+1) (n.log2+1)) ∧
      mk (evenArray n)*(1-X)^(n.log2+2)=sect (2^(n.log2+2)) (2*(n-2^n.log2)) (box (n.log2+1) (n.log2+1))) ∧
    (∀ n k : ℕ, 0<n →
      coeff k (mk (array n)*(1-X)^(n.log2+2))=
        if k<n.log2+1 then ∑ j∈range (k+1),((n.log2+2).choose j:ℚ)*array n (k-j)*(-1)^j else 0) ∧
    (∀ n : ℕ, congr4 (diagonal (4*n+1)) 2 ∧
      (morseBit n=1 → congr4 (diagonal (4*n)) 2 ∧ congr4 (diagonal (4*n+2)) 2)) := by
  sorry

end
end OMA.S_oeis_a381810
