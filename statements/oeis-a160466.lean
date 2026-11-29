import Mathlib

/-!
# Meijer's five factors for row sums of the Eta triangle
The row and column indices begin at 2 and 1 respectively. The first column
and the recurrence on the remaining columns are those of A160464.
-/
namespace OMA.S_oeis_a160466

def scale (n : ℕ) : ℚ := 2^(Nat.log 2 (n-1))
def q (n : ℕ) : ℚ := 1+(-1:ℚ)^(n-3)*((Nat.log 2 (n-1):ℚ)-(Nat.log 2 (n-2):ℚ))
def p (n : ℕ) : ℚ := 8*scale n*((2*n-1).factorial:ℚ)/4^n

def c : ℕ → ℚ
  | 0 | 1 => 0
  | 2 => -1/3
  | n+3 => (2*(n:ℚ)+4)*c (n+2)/(2*(n:ℚ)+5)-1/(((n:ℚ)+2)*(2*(n:ℚ)+5))

def eta : ℕ → ℕ → ℚ
  | 0, _ | 1, _ => 0
  | 2, m => if m=1 then -1 else 0
  | _+3, 0 => 0
  | n+3, 1 => p (n+3)*c (n+3)
  | n+3, m+2 => q (n+3)*(-eta (n+2) (m+1)+((n:ℚ)+2)^2*eta (n+2) (m+2))

def rows (n : ℕ) := ∑ i ∈ Finset.range (n-1), eta n (i+1)

def partialCat (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, (catalan (i+1):ℚ)/4^i

def a119951 (k : ℕ) : ℤ := (partialCat k).num
def a045896 (j : ℕ) : ℕ := ((j:ℚ)/((j+1)*(j+2))).den
def a160467 (j : ℕ) : ℕ := 2^(j.factorization 2-1)
def a000466 (j : ℕ) : ℚ := 4*(j:ℚ)^2-1
def a043529 (j : ℕ) : ℕ := if j+1=2^(Nat.log 2 (j+1)) then 1 else 2

def sf (n : ℕ) : ℚ :=
  if n%2=0 then (a045896 (n/2-2):ℚ)/a160467 (n/2)
  else a000466 (n/2)/a043529 (n/2-1)

def ff : ℕ → ℚ
  | 0 | 1 | 2 => 1
  | n+3 => sf (n+3)*ff (n+2)

theorem main : ∀ n : ℕ, 2 ≤ n → rows n = -(a119951 (n-1):ℚ)*ff n := by
  sorry

end OMA.S_oeis_a160466

