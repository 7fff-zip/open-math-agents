import Mathlib

namespace OMA.S_arxiv_2502_05875

abbrev RootSpace (I : Type*) := I →₀ ℝ

noncomputable def simpleRoot {I : Type*} (i : I) : RootSpace I := by
  classical
  exact Finsupp.single i 1

/-- The standard geometric representation, with zero matrix entries encoding infinity. -/
noncomputable def cartan {I : Type*} (M : CoxeterMatrix I) (i j : I) : ℝ :=
  if M i j = 0 then -2 else -2 * Real.cos (Real.pi / (M i j : ℝ))

noncomputable def reflect {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    RootSpace I :=
  v - (v.sum fun j z => z * cartan M j i) • simpleRoot i

def positiveRoots {I : Type*} (M : CoxeterMatrix I) : Set (RootSpace I) :=
  {v | (∀ i : I, 0 ≤ v i) ∧
    ∃ (i : I) (w : List I), w.foldl (reflect M) (simpleRoot i) = v}

def ClosedInRoots {I : Type*} (R B : Set (RootSpace I)) : Prop :=
  ∀ (u v : RootSpace I), u ∈ B → v ∈ B → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
    a • u + b • v ∈ R → a • u + b • v ∈ B

abbrev Biclosed {I : Type*} (M : CoxeterMatrix I) :=
  {B : Set (RootSpace I) // B ⊆ positiveRoots M ∧
    ClosedInRoots (positiveRoots M) B ∧
    ClosedInRoots (positiveRoots M) (positiveRoots M \ B)}

def IsSemidistributive (L : Type*) [Lattice L] : Prop :=
  (∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
  (∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)

def HasSeparatingFiniteQuotients (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x y : L, x ≠ y →
    ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
      letI := F
      ∃ f : CompleteLatticeHom L (Fin k), Function.Surjective f ∧ f x ≠ f y

/-- Section 1 conjecture, profinite semidistributivity of extended weak order. -/
theorem main :
    ∀ (I : Type) (M : CoxeterMatrix I),
      ∃ L : CompleteLattice (Biclosed M),
        (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
          @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  sorry

end OMA.S_arxiv_2502_05875
