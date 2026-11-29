import Mathlib
/-!
# Bala's proposed initial set of Type 1 primes
The product starts with 1. Its real and imaginary coordinates lie in
the integer quadratic algebra with generator squared equal to −5.
-/
namespace OMA.S_oeis_a363415
abbrev Quad (R : Type*) [CommRing R] := QuadraticAlgebra R (-5) 0

def factor (R : Type*) [CommRing R] (x : R) : Quad R := ⟨1,x⟩

def value (R : Type*) [CommRing R] (n : ℕ) : Quad R :=
  ∏ k ∈ Finset.range n, factor R (k+1 : ℕ)

def A (n : ℕ) : ℤ := (value ℤ n).re
def B (n : ℕ) : ℤ := (value ℤ n).im

def TypeOne (p : ℕ) : Prop := ∀ n : ℕ, ¬(p:ℤ) ∣ A n

def avoided : List ℕ := [5,11,13,31,53,79,97,113,137,157,179,193,197]
def oscillatory : List ℕ := [17,19,37,59,71,73,131,151,173,191,199]

/-- At arbitrarily late indices the prime divides some real coordinates and misses others. -/
def mixed (p : ℕ) : Prop := ∀ N : ℕ,
  (∃ n≥N, (p:ℤ) ∣ A n) ∧ ∃ n≥N, ¬(p:ℤ) ∣ A n

def halfBlock (M : ℕ) : ZMod M :=
  ∏ k ∈ Finset.range (M/2), (1+5*((k:ZMod M)+1)^2)

/-- The corrected census and its finite prime tests, together with the two
valuation behaviors among the primes in Bala's oscillatory list. -/
def CorrectedResults : Prop :=
  (∀ n, A n ≠ 0) ∧
  (∀ p : ℕ, p.Prime → (TypeOne p ↔ p≠2 ∧ ∀ r≤p, ¬(p:ℤ) ∣ A r)) ∧
  (∀ p : ℕ, p.Prime → (mixed p ↔ p≠2 ∧ halfBlock p≠0 ∧ ∃ r<p, (p:ℤ) ∣ A r)) ∧
  (∀ p : ℕ, p.Prime → (halfBlock p=0 ↔ ∃ s : ZMod p, s≠0 ∧ s^2= -5)) ∧
  (∀ p : ℕ, p.Prime → p≤199 →
    (TypeOne p ↔ p ∈ (139::avoided)) ∧ (mixed p ↔ p∈oscillatory)) ∧
  (∀ p : ℕ, p ∈ [19,37,59,131,151,173,191,199] → ∀ n, ¬(p:ℤ)^2 ∣ A n) ∧
  (∀ p : ℕ, p ∈ [17,71,73] → ∀ e N : ℕ, ∃ n≥N, (p:ℤ)^e ∣ A n)

/-- Bala's literal Type 1 prefix, ending at 197. -/
theorem main : ∀ p : ℕ, p.Prime → p≤197 → (TypeOne p ↔ p∈avoided) := by
  sorry

end OMA.S_oeis_a363415

