import Mathlib

/-!
# MathOverflow 202158: a normal basis of the maximal real subfield of a cyclotomic field

Source: https://mathoverflow.net/questions/202158
Credit: Sudharsan Rajendiran

Let `p` be an odd prime and `ζ` a primitive `2p`-th root of unity. The question asks whether
`α = 1 + ζ + ζ⁻¹ + ... + ζ^((p-1)/2) + ζ^(-(p-1)/2)` generates a normal basis of
`ℚ(ζ + ζ⁻¹)` over `ℚ`, i.e. whether the Galois conjugates of `α` form a basis of `ℚ(ζ + ζ⁻¹)`.

The question has no answers and states no conjectured answer; we state the positive answer
(numerically, the matrix of conjugates `σ τ (α)` is nonsingular for all odd primes `p < 60`).

Conventions: `ζ` is a complex number with `IsPrimitiveRoot ζ (2 * p)`, `K = ℚ(ζ + ζ⁻¹)` is the
intermediate field `ℚ⟮ζ + ζ⁻¹⟯` of `ℂ / ℚ`, and `α` is taken as an element `a : K` whose image in
`ℂ` is the sum above (such `a` exists since `ζ^k + ζ^(-k)` is a polynomial in `ζ + ζ⁻¹`). Forming a
normal basis means that the family `σ a`, indexed by `σ : K ≃ₐ[ℚ] K`, is linearly independent over
`ℚ` and spans `K`.
-/

namespace OMA.S_mo_202158

open IntermediateField

/-- The element `α = 1 + Σ_{k=1}^{(p-1)/2} (ζ^k + ζ^(-k))` of `ℂ`. -/
noncomputable def alpha (p : ℕ) (ζ : ℂ) : ℂ :=
  1 + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (ζ ^ k + ζ⁻¹ ^ k)

theorem main :
    ∀ (p : ℕ) (ζ : ℂ), p.Prime → p ≠ 2 → IsPrimitiveRoot ζ (2 * p) →
      ∀ a : ℚ⟮ζ + ζ⁻¹⟯, (a : ℂ) = alpha p ζ →
        LinearIndependent ℚ (fun σ : ℚ⟮ζ + ζ⁻¹⟯ ≃ₐ[ℚ] ℚ⟮ζ + ζ⁻¹⟯ => σ a) ∧
          Submodule.span ℚ (Set.range fun σ : ℚ⟮ζ + ζ⁻¹⟯ ≃ₐ[ℚ] ℚ⟮ζ + ζ⁻¹⟯ => σ a) = ⊤ := by
  sorry

end OMA.S_mo_202158
