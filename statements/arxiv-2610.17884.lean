import Mathlib

namespace OMA.S_arxiv_2610_17884

abbrev StableSets {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :=
  {S : Finset (Fin n) // S.card = k ∧ G.IsIndepSet (S : Set (Fin n))}

/-- Disjoint stable sets are the adjacent vertices of the stable Kneser graph. -/
def stableKneser {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 0 < k) :
    SimpleGraph (StableSets G k) where
  Adj S T := Disjoint S.val T.val
  symm := ⟨by
    intro S T h
    exact Disjoint.symm h⟩
  loopless := ⟨by
    intro S h
    have he : S.val = ∅ := (Finset.disjoint_self_iff_empty S.val).mp h
    have hk0 : k = 0 := by simpa [he] using S.property.1.symm
    omega⟩

/-- Conjecture 1.3, the characterization of tight stable Kneser graphs. -/
theorem main :
    ∀ (k n : ℕ) (hk : 2 ≤ k), 2 * k + 1 ≤ n → ∀ G : SimpleGraph (Fin n),
      (stableKneser G k (by omega : 0 < k)).chromaticNumber =
        ((n - 2 * k + 2 : ℕ) : ℕ∞) ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨
        ∀ C : G.ConnectedComponent,
          (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
          (∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) := by
  sorry

end OMA.S_arxiv_2610_17884
