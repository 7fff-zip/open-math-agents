import Mathlib

/-! MathOverflow 173531. An exact reduction to a clique instance with
n² assignment vertices and at most n⁴ pair checks. A full clique touching
the off-diagonal gives the nonidentity map by reading its assignments. -/
namespace OMA.S_mo_173531

def ok {M : Type*} [MetricSpace M] (K ε : ℝ) (a b : M × M) : Prop :=
  a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ K⁻¹*dist a.1 b.1 ≤ dist a.2 b.2 ∧
    dist a.2 b.2 ≤ K*dist a.1 b.1 ∧ (a.2 = b.1 → dist b.2 a.1 ≤ ε)

def compatibility (M : Type*) [MetricSpace M] (K ε : ℝ) : SimpleGraph (M × M) where
  Adj a b := ok K ε a b ∧ ok K ε b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

theorem main : ∀ (M : Type*) [Fintype M] [MetricSpace M] (K ε : ℝ),
    1 ≤ K → 0 < ε →
    ((∃ φ : M → M, (∃ x, φ x ≠ x) ∧
      (∀ x y, K⁻¹*dist x y ≤ dist (φ x) (φ y) ∧ dist (φ x) (φ y) ≤ K*dist x y) ∧
      ∀ x, dist (φ (φ x)) x ≤ ε) ↔
    ∃ C : Finset (M × M), C.card = Fintype.card M ∧
      (compatibility M K ε).IsClique (C : Set (M × M)) ∧ ∃ a ∈ C, a.1 ≠ a.2) := by sorry

end OMA.S_mo_173531
