import Mathlib

namespace OMA.S_arxiv_2502_04540

universe u

def cayleyGraph {G : Type u} [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

structure Move {V : Type u} (Γ : SimpleGraph V) where
  departure : V
  arrival : V
  walk : Γ.Walk departure arrival

def position {V : Type u} {Γ : SimpleGraph V} (start : V) (moves : ℕ → Move Γ) :
    ℕ → V
  | 0 => start
  | t + 1 => (moves t).arrival

def LegalMoves {V : Type u} {Γ : SimpleGraph V} (speed : ℕ) (start : V)
    (moves : ℕ → Move Γ) : Prop :=
  ∀ t, (moves t).departure = position start moves t ∧ (moves t).walk.length ≤ speed

structure CopStrategy {V : Type u} (Γ : SimpleGraph V) (k : ℕ) where
  initial : Fin k → V
  move : V → List (Move Γ) → Fin k → Move Γ

def Captured {V : Type u} {Γ : SimpleGraph V} {k : ℕ} (reach : ℕ) (start : V)
    (robber : ℕ → Move Γ) (cops : Fin k → ℕ → Move Γ) : Prop :=
  ∃ (t : ℕ) (i : Fin k),
    (∃ x ∈ (cops i t).walk.support, Γ.dist x (position start robber t) ≤ reach) ∨
      ∃ x ∈ (robber t).walk.support, Γ.dist (cops i t).arrival x ≤ reach

def EventuallyDefends {V : Type u} {Γ : SimpleGraph V} (base : V) (R : ℕ)
    (robber : ℕ → Move Γ) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ x ∈ (robber t).walk.support, R < Γ.dist base x

def HasWinningStrategy {V : Type u} (Γ : SimpleGraph V) (k : ℕ) (base : V)
    (copSpeed robberSpeed reach R : ℕ) : Prop :=
  ∃ s : CopStrategy Γ k, ∀ start : V, ∀ robber : ℕ → Move Γ,
    LegalMoves robberSpeed start robber →
    let cops := fun (i : Fin k) (t : ℕ) => s.move start ((List.range t).map robber) i
    (∀ i, LegalMoves copSpeed (s.initial i) (cops i)) ∧
      (Captured reach start robber cops ∨ EventuallyDefends base R robber)

def WeakWin {V : Type u} (Γ : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∀ base : V, ∃ copSpeed reach : ℕ, 0 < copSpeed ∧ 0 < reach ∧
    ∀ robberSpeed R : ℕ, 0 < robberSpeed → 0 < R →
      HasWinningStrategy Γ k base copSpeed robberSpeed reach R

def StrongWin {V : Type u} (Γ : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∀ base : V, ∃ copSpeed : ℕ, 0 < copSpeed ∧
    ∀ robberSpeed : ℕ, 0 < robberSpeed → ∃ reach : ℕ, 0 < reach ∧
      ∀ R : ℕ, 0 < R → HasWinningStrategy Γ k base copSpeed robberSpeed reach R

/-- Conjecture 6.3, the cop-number dichotomies for finitely presented groups. -/
theorem main :
    ∀ (G : Type u) [Group G] [Group.IsFinitelyPresented G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ →
      (WeakWin (cayleyGraph S) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S) k) ∧
        (StrongWin (cayleyGraph S) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S) k) := by
  sorry

end OMA.S_arxiv_2502_04540
