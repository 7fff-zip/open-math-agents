import Mathlib

/-! MathOverflow 330234. Three bits suffice for a negative answer.
All three pairwise marginals have full support, so the intersection
of their extended supports is the entire cube. -/
namespace OMA.S_mo_330234

abbrev Law := Bool → Bool → Bool → ℝ

def isLaw (p : Law) : Prop :=
  (∀ x y z, 0 ≤ p x y z) ∧ (∑ x, ∑ y, ∑ z, p x y z) = 1

def hasMarginals (p : Law) (m : Bool → Bool → ℝ) : Prop :=
  ∀ x y, (∑ z, p x y z) = m x y ∧ (∑ z, p x z y) = m x y ∧
    (∑ z, p z x y) = m x y

theorem main :
    ∃ m : Bool → Bool → ℝ, (∀ x y, 0 < m x y) ∧
      (∃ p : Law, isLaw p ∧ hasMarginals p m) ∧
      ¬ ∃ q : Law, isLaw q ∧ hasMarginals q m ∧ ∀ x y z, 0 < q x y z := by sorry

end OMA.S_mo_330234
