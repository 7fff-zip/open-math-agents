import Mathlib

/-!
# Is there an easy decision algorithm for the inhabitation problem for simple types?

Source: https://mathoverflow.net/questions/140045
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_140045

inductive Ty where
  | atom : ℕ → Ty
  | arr : Ty → Ty → Ty

def Ty.size : Ty → ℕ
  | .atom _ => 1
  | .arr σ τ => 1 + σ.size + τ.size

-- A context lists the types of its variables. Cons adds a fresh variable.
abbrev Goal := List Ty × Ty

/-- One search step replaces a pending goal by the subgoals in rule (i) or (ii). -/
def Step : List Goal → List Goal → Prop
  | [], _ => False
  | (Γ, τ) :: rest, next =>
      (∃ args : List Ty, args.foldr Ty.arr τ ∈ Γ ∧
        next = args.map (fun σ => (Γ, σ)) ++ rest) ∨
      (∃ σ ρ : Ty, τ = Ty.arr σ ρ ∧ next = (σ :: Γ, ρ) :: rest)

-- The source claims a polynomial bound in the size of the input target type,
-- for the nondeterministic procedure as described, with no check for repeated goals.
theorem main : ∃ p : Polynomial ℕ, ∀ (Γ : List Ty) (τ : Ty)
    (states : ℕ → List Goal) (k : ℕ), states 0 = [(Γ, τ)] →
    (∀ i < k, Step (states i) (states (i + 1))) → k ≤ p.eval τ.size := by
  sorry

end OMA.S_mo_140045
