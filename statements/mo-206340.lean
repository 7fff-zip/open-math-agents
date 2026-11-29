import Mathlib

/-!
Gorav Jindal asks for the dimension over an arbitrary field. The matrix has
one evaluation row per point of S and one derivative row per point of T. Points
in both sets contribute both rows, also in positive characteristic.
Source: https://mathoverflow.net/q/206340
-/

namespace OMA.S_mo_206340

noncomputable def conditions (K : Type*) [Field K] (d : ℕ) (S T : Finset K) :
    Polynomial.degreeLT K (d+1) →ₗ[K] ((↥S ⊕ ↥T) → K) :=
  LinearMap.pi fun i => match i with
    | Sum.inl s => (Polynomial.leval (s : K)).comp (Polynomial.degreeLT K (d+1)).subtype
    | Sum.inr t => ((Polynomial.leval (t : K)).comp Polynomial.derivative).comp
        (Polynomial.degreeLT K (d+1)).subtype

def rows (K : Type*) [Field K] (d : ℕ) (S T : Finset K) :
    Matrix (↥S ⊕ ↥T) (Fin (d+1)) K := fun i j =>
  match i with
  | Sum.inl s => (s : K) ^ (j : ℕ)
  | Sum.inr t => (j.val : K) * (t : K) ^ (j.val-1)

theorem main : ∀ (K : Type*) [Field K] (d : ℕ) (S T : Finset K),
    Module.finrank K (LinearMap.ker (conditions K d S T)) =
      d + 1 - (rows K d S T).rank ∧
    d + 1 - (S.card + T.card) ≤ Module.finrank K (LinearMap.ker (conditions K d S T)) := by sorry

end OMA.S_mo_206340
