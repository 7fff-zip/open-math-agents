import Mathlib

/-! MathOverflow 418517. Budgeted two-terminal network reliability, with
the nonadaptive choice confirmed in the source comments. For independent
edge trials use the Bernoulli product law below. More generally one may
supply the entire law of the potentially open edge set. -/
namespace OMA.S_mo_418517

abbrev Edge (n : ℕ) := Sym2 (Fin n)

noncomputable def productLaw {n : ℕ} (E : Finset (Edge n)) (p : Edge n → ℝ)
    (F : Finset (Edge n)) : ℝ := (∏ e ∈ F, p e) * ∏ e ∈ E \ F, (1-p e)

noncomputable def reliability {n : ℕ} (E : Finset (Edge n)) (μ : Finset (Edge n) → ℝ)
    (s t : Fin n) (A : Finset (Edge n)) : ℝ := by
  classical
  exact ∑ F ∈ E.powerset, if (SimpleGraph.fromEdgeSet (↑(A ∩ F) : Set (Edge n))).Reachable s t
    then μ F else 0

/-- Return every maximizer, also allowing an empty feasible set. -/
noncomputable def best {α β : Type*} [LinearOrder β] (choices : Finset α) (f : α → β) : Finset α := by
  classical
  exact if h : choices.Nonempty then
    choices.filter (fun x => f x = (choices.image f).max' (h.image f)) else ∅

theorem main : ∀ (n : ℕ) (E : Finset (Edge n)) (s t : Fin n)
    (μ : Finset (Edge n) → ℝ) (C : ℕ) (P : ℝ),
    (∀ F ∈ E.powerset, 0 ≤ μ F) → (∑ F ∈ E.powerset, μ F) = 1 →
    let r := reliability E μ s t
    let budget := E.powerset.filter (fun A => A.card ≤ C)
    let target := E.powerset.filter (fun A => P ≤ r A)
    (∀ A, A ∈ best budget r ↔ A ⊆ E ∧ A.card ≤ C ∧
      ∀ B ⊆ E, B.card ≤ C → r B ≤ r A) ∧
    (best budget r).Nonempty ∧
    (∀ A, A ∈ best target (fun B => OrderDual.toDual B.card) ↔
      A ⊆ E ∧ P ≤ r A ∧ ∀ B ⊆ E, P ≤ r B → A.card ≤ B.card) ∧
    ((best target (fun B => OrderDual.toDual B.card)).Nonempty ↔
      ∃ B ⊆ E, P ≤ r B) ∧ Monotone r ∧
    (∀ p : Edge n → ℝ, (∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) →
      (∀ F ∈ E.powerset, 0 ≤ productLaw E p F) ∧ (∑ F ∈ E.powerset, productLaw E p F) = 1) := by sorry

end OMA.S_mo_418517
