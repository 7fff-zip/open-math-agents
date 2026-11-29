import Mathlib

/-!
# Meijer's common Zeta and Lambda multipliers
The Boolean parameter chooses the first Maple construction (false, Zeta) or
the second (true, Lambda). In the latter the argument of Delta is n−1.
-/
namespace OMA.S_oeis_a160479
noncomputable section

def divided (b : Bool) (j : ℕ) : ℚ :=
  (if b then 1-(2:ℚ)^(2*j-1) else 1) * bernoulli (2*j)/(2*j)

def cfn (b : Bool) : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | i+1,k+1 => (if b then 2*i+1 else i+1)^2*cfn b i k+cfn b i (k+1)

def signedWeight (b : Bool) (n j : ℕ) : ℤ :=
  (-1:ℤ)^(if b then j else j+n+1)*(cfn b (n-1) (n-j):ℤ)

def transform (b : Bool) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (signedWeight b n (i+1):ℚ)*divided b (i+1)

def fac (b : Bool) (n : ℕ) : ℕ :=
  (if b then 2*4^(n-1) else 1)*(2*n-1).factorial

def omegaDelta (b : Bool) (n : ℕ) : ℚ := transform b n / fac b n

def bTerm (b : Bool) (n : ℕ) : ℚ :=
  (if b then 2*(n:ℚ) else (2*(n:ℚ)+1)*n) * (omegaDelta b n).den / 4^n

/-- Clear a shared denominator, take the natural least common multiple and rescale. -/
def qlcm (x y : ℚ) : ℚ :=
  ((x.num.natAbs*y.den).lcm (y.num.natAbs*x.den):ℚ)/(x.den*y.den)

def cTerm (b : Bool) : ℕ → ℚ
  | 0 => 0
  | 1 => bTerm b 1
  | n+2 => qlcm (cTerm b (n+1)*
        (if b then (2*(n:ℚ)+4)*(2*n+3) else (((n:ℚ)+2)*(2*n+5)/2))) (bTerm b (n+2))

def cm (b : Bool) (n : ℕ) : ℚ := if b then cTerm b n / (6*(2*n).factorial)
  else cTerm b n *4^n/(6*(2*n+1).factorial)

def trigger (n p : ℕ) : Prop := p.Prime ∧ ∃ e, 0<e ∧ n=(p/2)*p^e

def a217983 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, trigger n p then h.choose else 1

def a128060 (n : ℕ) := if (2*n-1).Prime then 1 else 2*n-1

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ b : Bool,
    cm b (n-1)/cm b (n-2) = ((2*n-1:ℕ):ℚ)*a217983 (n-1)/a128060 n := by
  sorry

end
end OMA.S_oeis_a160479

