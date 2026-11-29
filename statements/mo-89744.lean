import Mathlib

namespace OMA.S_mo_89744

open Set TopologicalSpace
open scoped MeasureTheory

variable {X : Type*} [MetricSpace X]

/-- The least σ-algebra making the evaluations on S measurable. -/
def evaluations (S : Set X) : MeasurableSpace C(X, ℝ) :=
  ⨆ x : S, MeasurableSpace.comap (fun f : C(X, ℝ) => f x) (borel ℝ)

/-- The germ σ-algebra. On a compact metric space the closed sets are precisely
the compact sets, including the empty set. -/
def germ (D : Closeds X) : MeasurableSpace C(X, ℝ) :=
  ⨅ r : Ioi (0 : ℝ), evaluations (Metric.thickening r D.carrier)

variable (X) in
/-- The family of germ σ-algebras, ordered by actual inclusion of measurable sets. -/
def germFamily : Set (MeasurableSpace C(X, ℝ)) :=
  range (germ (X := X))

/-- The germ family is order-isomorphic to the closed-set lattice, is right-continuous,
and has the Borel σ-algebra as its largest member. In the lattice of all σ-algebras
arbitrary meets are intersections and joins are generated unions. Even inside the
Borel σ-algebra, distributivity fails when X is nonempty. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X],
    (∀ (D : Closeds X) (x : X),
      @Measurable _ _ (germ D) (borel ℝ) (fun f : C(X, ℝ) => f x) ↔ x ∈ D) ∧
    (∃ e : Closeds X ≃o germFamily X, ∀ D, (e D).val = germ D) ∧
    (∀ D : Closeds X, germ D = ⨅ r : Ioi (0 : ℝ),
      germ ⟨Metric.cthickening r D.carrier, Metric.isClosed_cthickening⟩) ∧
    germ (⊤ : Closeds X) = borel C(X, ℝ) ∧
    (∀ M : Set (MeasurableSpace C(X, ℝ)),
      (∀ E, MeasurableSet[sInf M] E ↔ ∀ m ∈ M, MeasurableSet[m] E) ∧
      sSup M = MeasurableSpace.generateFrom {E | ∃ m ∈ M, MeasurableSet[m] E}) ∧
    (Nonempty X → ∃ a b c : MeasurableSpace C(X, ℝ),
      a ≤ borel C(X, ℝ) ∧ b ≤ borel C(X, ℝ) ∧ c ≤ borel C(X, ℝ) ∧
      a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) := by
  sorry

end OMA.S_mo_89744
