import Mathlib

namespace OMA.S_arxiv_2610_17798

def BruhatLE {I W : Type} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ (u v : List I),
    cs.IsReduced u ∧ cs.IsReduced v ∧ cs.wordProd u = x ∧ cs.wordProd v = y ∧
      u.Sublist v

abbrev Interval {I W : Type} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (x y : W) :=
  {z : W // BruhatLE cs x z ∧ BruhatLE cs z y}

def HasMeetsAndJoins {I W : Type} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∀ a b : Interval cs x y,
    (∃ l : Interval cs x y, BruhatLE cs l.val a.val ∧ BruhatLE cs l.val b.val ∧
      ∀ z : Interval cs x y, BruhatLE cs z.val a.val → BruhatLE cs z.val b.val →
        BruhatLE cs z.val l.val) ∧
    (∃ u : Interval cs x y, BruhatLE cs a.val u.val ∧ BruhatLE cs b.val u.val ∧
      ∀ z : Interval cs x y, BruhatLE cs a.val z.val → BruhatLE cs b.val z.val →
        BruhatLE cs u.val z.val)

abbrev Face {d : ℕ} (P : Set (Fin d → ℝ)) :=
  {F : Set (Fin d → ℝ) // IsExposed ℝ P F}

/-- Theorem 1.1, every nontrivial lattice Bruhat interval has a polytopal realization. -/
theorem main :
    ∀ (I W : Type) [Group W] (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (x y : W),
      BruhatLE cs x y → x ≠ y → HasMeetsAndJoins cs x y →
        let d := cs.length y - cs.length x - 1
        ∃ (v : Finset (Fin d → ℝ)), v.Nonempty ∧
          let P := convexHull ℝ (v : Set (Fin d → ℝ))
          affineSpan ℝ P = ⊤ ∧
          ∃ e : Interval cs x y ≃ Face P,
            ∀ a b : Interval cs x y, BruhatLE cs a.val b.val ↔ (e a).val ⊆ (e b).val := by
  sorry

end OMA.S_arxiv_2610_17798
