import Mathlib

/-!
# Fields over which every cubic has a root

The classification by finite extensions works in all characteristics, including inseparable extensions in characteristic three.

Source: https://mathoverflow.net/questions/164219
Credit: @marcusbuffett
-/

namespace OMA.S_mo_164219

universe u

open Polynomial

theorem main : ∀ (K : Type u) [Field K],
    (∀ p : K[X], p.natDegree = 3 → ∃ x : K, p.IsRoot x) ↔
      ∀ (L : Type u) [Field L] [Algebra K L], Module.finrank K L ≠ 3 := by sorry

end OMA.S_mo_164219
