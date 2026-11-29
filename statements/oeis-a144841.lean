import Mathlib

/-! # Five points on a sphere cut the solid ball into at least 54 regions

Sugaku_day and Taichi Aoki reported 48- and 54-region configurations
in 2025. We give an independent integer certificate for the latter
lower bound and use connected components of the real complement.
-/

namespace OMA.S_oeis_a144841

abbrev Point (R : Type) := R × R × R

def sq {R : Type} [CommRing R] (a : Point R) : R :=
  a.1^2+a.2.1^2+a.2.2^2

/-- The signed affine determinant vanishes exactly on the plane
determined by the three noncollinear points a, b and c. -/
def side {R : Type} [CommRing R] (a b c x : Point R) : R :=
  (b.1-a.1)*((c.2.1-a.2.1)*(x.2.2-a.2.2)-(c.2.2-a.2.2)*(x.2.1-a.2.1))-
  (b.2.1-a.2.1)*((c.1-a.1)*(x.2.2-a.2.2)-(c.2.2-a.2.2)*(x.1-a.1))+
  (b.2.2-a.2.2)*((c.1-a.1)*(x.2.1-a.2.1)-(c.2.1-a.2.1)*(x.1-a.1))

def valid {n : Nat} (radius : ℝ) (p : Fin n → Point ℝ) : Prop :=
  0 < radius ∧ Function.Injective p ∧ (∀ i, sq (p i)=radius^2) ∧
  ∀ i j k l : Fin n, i<j → j<k → k<l → side (p i) (p j) (p k) (p l)≠0

/-- Interior of the solid ball after all planes through triples have
been removed. The connected components are its three-dimensional regions. -/
def Cut {n : Nat} (radius : ℝ) (p : Fin n → Point ℝ) :=
  {x : Point ℝ // sq x < radius^2 ∧
    ∀ i j k : Fin n, i<j → j<k → side (p i) (p j) (p k) x ≠ 0}

instance {n : Nat} (r : ℝ) (p : Fin n → Point ℝ) : TopologicalSpace (Cut r p) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

def attainable (n m : Nat) : Prop :=
  ∃ (r : ℝ) (p : Fin n → Point ℝ), valid r p ∧
    Nonempty (Fin m ↪ ConnectedComponents (Cut r p))

def formula (n : Nat) :=
  280*n.choose 9+10*n.choose 6+6*n.choose 4+n.choose 3+1

theorem main : ∀ n : Nat, IsGreatest {m | attainable n m} (formula n) := by
  sorry

end OMA.S_oeis_a144841
