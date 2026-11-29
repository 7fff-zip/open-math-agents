import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2610_38287

abbrev LatticePoint (n : ℕ) := Fin n → ℤ
abbrev RealPoint (n : ℕ) := Fin n → ℝ
abbrev Corner (n : ℕ) := Fin n → Fin 2

def realPoint {n : ℕ} (y : LatticePoint n) : RealPoint n :=
  fun i => (y i : ℝ)

def localValues {n : ℕ} (f : LatticePoint n → WithTop ℝ) (x : RealPoint n) : Set ℝ :=
  {r | ∃ (support : Finset (LatticePoint n)) (a v : LatticePoint n → ℝ),
    (∀ y ∈ support, 0 < a y ∧ f y = (v y : WithTop ℝ) ∧
      ∀ i : Fin n, |x i - (y i : ℝ)| < 1) ∧
    (∑ y ∈ support, a y) = 1 ∧
    (∑ y ∈ support, a y • realPoint y) = x ∧
    r = ∑ y ∈ support, a y * v y}

noncomputable def localExtension {n : ℕ} (f : LatticePoint n → WithTop ℝ)
    (x : RealPoint n) : WithTop ℝ := by
  classical
  exact if (localValues f x).Nonempty then (sInf (localValues f x) : ℝ) else ⊤

def IntegrallyConvex {n : ℕ} (f : LatticePoint n → WithTop ℝ) : Prop :=
  Convex ℝ {p : RealPoint n × ℝ | localExtension f p.1 ≤ (p.2 : WithTop ℝ)}

/-- Round the midpoint numerator on the doubled integer lattice. -/
def roundedMidpoint (wantOdd : Bool) (s : ℤ) : ℤ :=
  let lower := s / 2
  if s % 2 = 0 ∨ decide (lower % 2 = 1) = wantOdd then lower else lower + 1

def UJConvex {n : ℕ} (g : LatticePoint n → WithTop ℝ) : Prop :=
  ∀ x y : LatticePoint n,
    g (fun i => roundedMidpoint true (x i + y i)) +
      g (fun i => roundedMidpoint false (x i + y i)) ≤ g x + g y

def Extendable {n : ℕ} (f : LatticePoint n → WithTop ℝ) : Prop :=
  ∃ g : LatticePoint n → WithTop ℝ, UJConvex g ∧
    ∀ x : LatticePoint n, g (fun i => 2 * x i) = f x

def atCorner {n : ℕ} (f : LatticePoint n → WithTop ℝ) (z : LatticePoint n)
    (x : Corner n) : WithTop ℝ :=
  f (fun i => z i + ((x i).val : ℤ))

def DConvexAt {n : ℕ} (f : LatticePoint n → WithTop ℝ) (z : LatticePoint n) : Prop :=
  ∃ T : Finset (Fin n), ∀ x y : Corner n,
    atCorner f z (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) +
      atCorner f z (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) ≤
      atCorner f z x + atCorner f z y

/-- Theorem 4, the characterization by integral convexity and reflected cube restrictions. -/
theorem main :
    ∀ (n : ℕ) (f : LatticePoint n → WithTop ℝ),
      let localUJ := UJConvex (fun x : LatticePoint n =>
        localExtension f (fun i => (x i : ℝ) / 2))
      let allD := ∀ z : LatticePoint n, DConvexAt f z
      (localUJ ↔ Extendable f ∧ allD) ∧
        (localUJ ↔ IntegrallyConvex f ∧ allD) := by
  sorry

end OMA.S_arxiv_2610_38287
