import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1909_09870

def adjacent {v e : ℕ} (source target : Fin e → Fin v) (deleted : Option (Fin e))
    (x y : Fin v) : Prop :=
  ∃ i : Fin e, some i ≠ deleted ∧
    ((source i = x ∧ target i = y) ∨ (source i = y ∧ target i = x))

def incident {v e : ℕ} (source target : Fin e → Fin v) (x : Fin v) (i : Fin e) : Prop :=
  source i = x ∨ target i = x

def threeEdgeColourable {v e : ℕ} (source target : Fin e → Fin v) : Prop :=
  ∃ c : Fin e → Fin 3, ∀ (x : Fin v) (i j : Fin e), i ≠ j →
    incident source target x i → incident source target x j → c i ≠ c j

def hasCircularFlow {v e : ℕ} (source target : Fin e → Fin v) (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ f : Fin e → ℝ,
    (∀ i, 1 ≤ |f i| ∧ |f i| ≤ r - 1) ∧
    ∀ x : Fin v,
      (∑ i : Fin e, if source i = x then f i else 0) =
        ∑ i : Fin e, if target i = x then f i else 0

/-- The sharpened order-dependent lower bound for cubic graphs. -/
theorem main :
    ∀ (k v e : ℕ) (source target : Fin e → Fin v),
      0 < k → 0 < v → v ≤ 8 * k + 8 →
      (∀ i, source i ≠ target i) →
      (∀ x, (Finset.univ.filter (fun i => source i = x)).card +
        (Finset.univ.filter (fun i => target i = x)).card = 3) →
      (∀ x y, Relation.ReflTransGen (adjacent source target none) x y) →
      (∀ i, Relation.ReflTransGen (adjacent source target (some i)) (source i) (target i)) →
      ¬ threeEdgeColourable source target →
      ∀ r : ℝ, hasCircularFlow source target r → 4 + 1 / (k : ℝ) ≤ r := by
  sorry

end OMA.S_arxiv_1909_09870
