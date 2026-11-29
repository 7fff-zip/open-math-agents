import Mathlib

namespace OMA.S_oeis_a357959

/-- Apéry's numbers for ζ(3), A005259. -/
def W (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k)^2 * ((n+k).choose k)^2

/-- Apéry's numbers for ζ(2), A005258. -/
def Z (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k)^2 * (n+k).choose k

def PrimeCongruences : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  (5 * W (p-1) + 2 * Z p ≡ 11 [MOD p^5]) ∧
  (W (p-1)^5 * Z p^6 ≡ 3^6 [MOD p^5])

def HigherCongruences : Prop := ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
  (5 * W (p^r-1) + 2 * Z (p^r) ≡
    5 * W (p^(r-1)-1) + 2 * Z (p^(r-1)) [MOD p^(3*r+3)]) ∧
  (W (p^r-1)^5 * Z (p^r)^6 ≡
    W (p^(r-1)-1)^5 * Z (p^(r-1))^6 [MOD p^(3*r+3)])

/-- The three supercongruence conjectures in Peter Bala's October 2022 A357959 entry. -/
def Statement : Prop := PrimeCongruences ∧ HigherCongruences

theorem main : Statement := by sorry

end OMA.S_oeis_a357959
