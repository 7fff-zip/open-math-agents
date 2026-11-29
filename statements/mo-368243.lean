import Mathlib

namespace OMA.S_mo_368243

open Polynomial

def psi {p : ℕ} (a : ZMod p) (v : ZMod p × ZMod p) : ZMod p :=
  v.1 ^ 2 + v.2 ^ 2 - v.1 + v.2 - a * v.1 * v.2

theorem main : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ a : ZMod p,
    Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1) →
    ∃ R : Finset (ZMod p × ZMod p), R.card = p - 1 ∧
      Set.BijOn (psi a) (R : Set _) {t | t ≠ 0} := by
  sorry

end OMA.S_mo_368243
