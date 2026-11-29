import Mathlib

namespace OMA.S_mo_336558

/-- MathOverflow 336558, "defining "half" of a quadratic form over ℤ₂"
https://mathoverflow.net/questions/336558

Let `V` be a vector space over `ℤ₂ = ZMod 2`. The asker considers functions `P : V → ℤ₂` with
`P (x + y) = P x + P y + B x y` for all `x, y`, where `B` is a bilinear form (which the asker notes
is necessarily even), and asks for a general characterization of such `P` (e.g. on `ℤ₂²`, `P` = 1
on every nonzero vector, with `B` the unique even form).

We state the characterization for finite-dimensional `V` and a given bilinear form `B`:
* such a `P` exists if and only if `B` is even (alternating): `B x x = 0` for all `x`;
* when `B` is even, the functions `P` with this property are exactly `2 ^ dim V` in number
  (they form a torsor under the dual space: any two differ by a linear functional). -/
theorem main : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V),
    ((∃ P : V → ZMod 2, ∀ x y, P (x + y) = P x + P y + B x y) ↔ ∀ x, B x x = 0) ∧
    ((∀ x, B x x = 0) →
      Nat.card {P : V → ZMod 2 // ∀ x y, P (x + y) = P x + P y + B x y} =
        2 ^ Module.finrank (ZMod 2) V) := by
  sorry

end OMA.S_mo_336558
