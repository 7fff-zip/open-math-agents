import Mathlib

/-!
# Linear orders on nonzero vectors of naturals with the seesaw property

Source: https://mathoverflow.net/questions/269366

Question (MathOverflow 269366, 2017). Describe all linear orders `≤` on `ℕ^k \ {0}` (with
`k > 0`) such that for all `a, b ∈ ℕ^k \ {0}`
`min {a, b} ≤ a + b ≤ max {a, b}`, where the sum is taken componentwise.

`main` states the answer for linear orders: there are none. For every `k > 0`, no linear order
on `ℕ^k \ {0}` has this property.

Conventions:
* `ℕ^k \ {0}` is the type `NZ k` of functions `Fin k → ℕ` that are not identically zero; it is
  introduced with `def` so that it carries no order of its own.
* `add a b` is the componentwise sum, which is again nonzero.
-/

namespace OMA.S_mo_269366

/-- The nonzero vectors in `ℕ^k`. -/
def NZ (k : ℕ) : Type := {a : Fin k → ℕ // a ≠ 0}

/-- Componentwise sum of two nonzero vectors. -/
def add {k : ℕ} (a b : NZ k) : NZ k :=
  ⟨a.1 + b.1, fun h => a.2 (funext fun i => Nat.eq_zero_of_add_eq_zero_right (congrFun h i))⟩

/-- For `k > 0` there is no linear order on `ℕ^k \ {0}` with
`min {a, b} ≤ a + b ≤ max {a, b}` for all `a` and `b`. -/
theorem main :
    ∀ k : ℕ, 0 < k → ∀ [LinearOrder (NZ k)],
      ¬ ∀ a b : NZ k, min a b ≤ add a b ∧ add a b ≤ max a b := by
  sorry

end OMA.S_mo_269366
