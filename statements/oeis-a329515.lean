import Mathlib

/-! # Coordination sequences of even and odd honeycomb cylinders
-/

namespace OMA.S_oeis_a329515

abbrev Point := ℤ × ℤ

/-- The two colors of the honeycomb alternate. From an even vertex
the three edges go to the same pair of axial coordinates or to one
of the two preceding coordinates. The odd step reverses these edges. -/
def reached : Nat → Point → Bool
  | 0,p => decide (p=(0,0))
  | r+1,p => if r%2=0 then
      reached r p || reached r (p.1+1,p.2) || reached r (p.1,p.2+1)
    else reached r p || reached r (p.1-1,p.2) || reached r (p.1,p.2-1)

noncomputable def endpoints (r : Nat) : Finset Point :=
  ((Finset.Icc (-(r:ℤ)) r) ×ˢ (Finset.Icc (-(r:ℤ)) r)).filter (fun p => reached r p=true)

/-- Identify the two sides of the strip by an axial translation.
For width 2n the translation is (n,n), for width 2n+1 it is (n+1,n). -/
def orbit (u v : Nat) : Setoid Point where
  r p q := ∃ k : ℤ, p.1=q.1+k*u ∧ p.2=q.2+k*v
  iseqv := {
    refl := fun p => ⟨0,by simp⟩
    symm := by
      rintro p q ⟨k,h,j⟩
      exact ⟨-k,by constructor <;> linarith⟩
    trans := by
      rintro p q s ⟨k,h,j⟩ ⟨l,h',j'⟩
      exact ⟨k+l,by constructor <;> linarith⟩ }

noncomputable def ball (u v r : Nat) : Finset (Quotient (orbit u v)) := by
  classical exact (endpoints r).image (Quotient.mk (orbit u v))

/-- The graph is bipartite. Vertices at distance r are the endpoints
of r-edge walks that did not already occur at distance r-2. -/
noncomputable def sphere (u v r : Nat) : Nat := by
  classical exact if r<2 then (ball u v r).card else (ball u v r \ ball u v (r-2)).card

noncomputable def growth (u v : Nat) : PowerSeries ℤ :=
  PowerSeries.mk (fun r => (sphere u v r:ℤ))

/-- The numerator for a circumference of at least two. The finite
geometric sum is x²(1−x^(w−2))/(1−x). -/
noncomputable def numerator (w : Nat) : PowerSeries ℤ :=
  1 + PowerSeries.monomial 1 2 +
  (∑ j ∈ Finset.Ico 2 w, PowerSeries.monomial j 3) +
  PowerSeries.monomial w (2-(w/2:Nat):ℤ) +
  PowerSeries.monomial (w+1) (1-((w+1)/2:Nat):ℤ)

theorem main : ((1-PowerSeries.X)*growth 1 0=1+PowerSeries.X) ∧ ∀ n : Nat, 0<n → (1-PowerSeries.X)*growth (n+1) n=numerator (2*n+1) := by
  sorry

end OMA.S_oeis_a329515
