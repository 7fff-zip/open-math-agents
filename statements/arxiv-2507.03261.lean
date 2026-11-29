import Mathlib

namespace OMA.S_arxiv_2507_03261

/-- A subdivision whose edges each have the indicated number of disjoint paths. -/
def HasSubdivision {B E V : Type} (H : SimpleGraph V) (ends : E → B × B)
    (length copies : ℕ) : Prop :=
  ∃ f : (B ⊕ (E × Fin copies × Fin (length - 1))) ↪ V,
    ∀ (e : E) (i : Fin copies),
      (f (Sum.inl (ends e).1) ::
        (List.ofFn (fun j : Fin (length - 1) => f (Sum.inr (e, i, j))) ++
          [f (Sum.inl (ends e).2)])).IsChain H.Adj

abbrev bipartiteEnds {s t : ℕ} (e : Fin s × Fin t) : (Fin s ⊕ Fin t) × (Fin s ⊕ Fin t) :=
  (Sum.inl e.1, Sum.inr e.2)

abbrev completeEnds {p : ℕ} (e : {x : Fin p × Fin p // x.1 < x.2}) : Fin p × Fin p :=
  e.val

/-- A uniform upper bound for the asymmetric extremal number. -/
def HasBound {B E : Type} (ends : E → B × B) (length copies : ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < m → m ≤ n →
    ∀ (H : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel H.Adj],
      (∀ x y : Fin m, ¬ H.Adj (Sum.inl x) (Sum.inl y)) →
      (∀ x y : Fin n, ¬ H.Adj (Sum.inr x) (Sum.inr y)) →
      ¬ HasSubdivision H ends length copies →
      (H.edgeFinset.card : ℝ) ≤ C * ((m : ℝ) ^ a * (n : ℝ) ^ (1 / 2 : ℝ) + n)

/-- Section 6.1, improving the error terms in Theorems 1.6 and 1.7 to linear. -/
theorem main :
    (∀ k r s t : ℕ, 0 < k → 0 < r → 0 < s → 0 < t →
      HasBound (@bipartiteEnds s t) (2 * k) r (1 / 2 + 1 / (2 * (k : ℝ)))) ∧
    (∀ k s t : ℕ, 0 < k → 0 < s → 0 < t →
      HasBound (@bipartiteEnds s t) (2 * k) 1 (1 / 2 + 1 / (2 * (k : ℝ)) - 1 / (2 * k * s))) ∧
    (∀ k p r : ℕ, 0 < k → 0 < p → 0 < r →
      HasBound (@completeEnds p) (2 * k) r (1 / 2 + 1 / (2 * (k : ℝ)))) := by
  sorry

end OMA.S_arxiv_2507_03261
