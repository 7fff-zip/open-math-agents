import Mathlib

/-!
# max-flow at max-cost

Source: https://mathoverflow.net/questions/241944
Credit: @Aryan-Poonacha

As in the question and its answer, gain is additive per unit sent on an arc.
The final reference to minimum cost on the original network is read as maximum
gain, the objective stated at the start. Ties between maximum flows are allowed.
-/

namespace OMA.S_mo_241944

/-- Net outward flow at a vertex, with the arcs indexed separately. -/
noncomputable def net {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (f : E → ℝ) (v : V) : ℝ :=
  (∑ e, if tail e = v then f e else 0) - ∑ e, if head e = v then f e else 0

def feasible {V E : Type*} [DecidableEq V] [Fintype E] (tail head : E → V)
    (s t : V) (cap f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ cap e) ∧ ∀ v, v ≠ s → v ≠ t → net tail head f v = 0

def maxFlow {V E : Type*} [DecidableEq V] [Fintype E] (tail head : E → V)
    (s t : V) (cap f : E → ℝ) : Prop :=
  feasible tail head s t cap f ∧
    ∀ g, feasible tail head s t cap g → net tail head g s ≤ net tail head f s

noncomputable def cost {E : Type*} [Fintype E] (c f : E → ℝ) : ℝ := ∑ e, c e * f e

theorem main : ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (s t : V) (_hst : s ≠ t) (cap c : E → ℝ)
    (_hcap : ∀ e, 0 ≤ cap e) (f : E → ℝ) (_hf : maxFlow tail head s t cap f),
    ((∀ g, maxFlow tail head s t cap g → cost (-c) f ≤ cost (-c) g) ↔
     (∀ g, maxFlow tail head s t cap g → cost c g ≤ cost c f)) ∧
    -(cost (-c) f) = cost c f := by
  sorry

end OMA.S_mo_241944
