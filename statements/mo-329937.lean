import Mathlib

/-!
# Linear intersection structures with large coloring number

Source: https://mathoverflow.net/questions/329937
Credit: @max-otc

Claim (asked, stated in the expected direction 'yes'): for n > 1, if a linear intersection structure
on [n] is not (n-1)-colorable and all its members have more than 2 elements, then all members have the same size.
Conventions: [n] is modelled as Fin n; a structure is a Finset of Finsets of Fin n.
A coloring gives different colors to distinct members that intersect.
-/

namespace OMA.S_mo_329937

/-- Linear intersection structure: distinct members share at most one point. -/
def IsLinear {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  ∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ → (L₁ ∩ L₂).card ≤ 1

/-- The structure is k-colorable: a map to Fin k separating distinct intersecting members. -/
def IsColorable {n : ℕ} (S : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → Fin k, ∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ →
    (L₁ ∩ L₂).Nonempty → c L₁ ≠ c L₂

theorem main : ∀ n : ℕ, 1 < n → ∀ S : Finset (Finset (Fin n)),
    IsLinear S → ¬ IsColorable S (n - 1) → (∀ L ∈ S, 2 < L.card) →
    ∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁.card = L₂.card := by
  sorry

end OMA.S_mo_329937
