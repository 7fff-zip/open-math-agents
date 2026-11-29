import Mathlib

/-!
# MathOverflow 464613: Subgroups of GL_2(Z/2^n Z)

Source: https://mathoverflow.net/questions/464613
Credit: Sudharsan Rajendiran

For `n ≥ 3` the question asks whether there is a subgroup `H ≤ GL_2(ℤ/2^nℤ)` of `2`-power order such
that `det : H → (ℤ/2^nℤ)ˣ` is surjective, `H/Φ(H) ≅ (ℤ/2ℤ)^2` (`Φ` the Frattini subgroup), `-I ∈ H`,
and `H` contains every matrix `I + 2^(n-1) X` with `X ∈ M_2(𝔽_2)`. The asker reports that for
`3 ≤ n ≤ 9` no subgroup satisfies all four conditions. We state the expected answer: for every
`n ≥ 3` no such subgroup exists.

Conventions: `X` ranges over all matrices over `ℤ/2^nℤ`, since `2^(n-1) X` only depends on `X mod 2`;
`(ℤ/2ℤ)^2` is `Multiplicative (Fin 2 → ZMod 2)`; `2`-power order is `IsPGroup 2 H`.
-/

namespace OMA.S_mo_464613

/-- The four conditions of the question on a subgroup `H ≤ GL_2(ℤ/2^nℤ)` of `2`-power order. -/
def Good (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod (2 ^ n)))) : Prop :=
  IsPGroup 2 H ∧
    (∀ u : (ZMod (2 ^ n))ˣ, ∃ g ∈ H, Matrix.GeneralLinearGroup.det g = u) ∧
    Nonempty ((↥H ⧸ frattini ↥H) ≃* Multiplicative (Fin 2 → ZMod 2)) ∧
    (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod (2 ^ n))) ∈ H ∧
    ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod (2 ^ n)),
      (∃ X : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n)),
        (g : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))) = 1 + (2 ^ (n - 1) : ZMod (2 ^ n)) • X) →
      g ∈ H

theorem main :
    ∀ n : ℕ, 3 ≤ n → ¬ ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod (2 ^ n))), Good n H := by
  sorry

end OMA.S_mo_464613
