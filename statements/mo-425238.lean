import Mathlib

namespace OMA.S_mo_425238

noncomputable def pairingExp {G : Type*} (Q : G → G → ℚ) (x y : G) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Q x y : ℂ))

theorem main :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (Q : G → G → ℚ) (detQ : ℝ),
      (∀ x y z : G, Q (x + y) z = Q x z + Q y z) →
      (∀ x y z : G, Q x (y + z) = Q x y + Q x z) →
      (∀ x : G, x ≠ 0 → ∃ y : G, pairingExp Q x y ≠ 1) →
      |detQ| = (Fintype.card G : ℝ) →
      ∀ h h' : G,
        (Complex.ofReal (|detQ|))⁻¹ *
            ∑ h'' : G, pairingExp Q (h - h') h'' =
          if h = h' then 1 else 0 := by
  sorry

end OMA.S_mo_425238
